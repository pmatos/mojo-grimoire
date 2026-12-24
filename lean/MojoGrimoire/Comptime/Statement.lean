import MojoGrimoire.Comptime.Meaning
import MojoGrimoire.Comptime.PartsRead

/-!
The statements of a program with their compile-time code replaced by the plain
statements it stands for, in a body that a run reaches.

`comptime if` keeps the branch that its condition chooses. Unless the
condition is known before anything is computed (`norm`), the values of
the function die as in an `if` of the running program: a variable that only
another branch uses dies where the chosen one begins. So an `if` of the
running program stands there, in which a use of each such variable stands
for the other branches, those of each `elif` included. `comptime for` is a loop for the
same reason, whose round `k` runs the body with the `k`th value as a
constant. What follows a `return` is not reached, but for a `return` in a
chosen branch, after which the claims and constants still are
(`tests/sweep/comptime-if/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether some fields of the variable `x` may have no value in `sc`: it is
the result of an initializer, was declared without a value, or gave a field
away. -/
def Scope.partly (sc : Scope) (x : Name) : Bool :=
  sc.within.params.any (fun p => p.conv == .out && p.name == x) || Stmt.blockOpens x (sc.wrap [])

/-- The parts `ps` of variables as places, but for the constants of a type,
which are no part of a value. -/
def partPlaces (r : Reader) (sc : Scope) (ps : List Part) : M (List Place) :=
  (ps.eraseDups.map fun (x, p) => p.foldl Place.field (.var x)).filterM fun p => do
    pure !((← r.known sc p) matches some (.value ..))

/-- The variables of the running program in `sc`. -/
def Scope.variables (sc : Scope) : List Name :=
  ((sc.names.filter fun (_, m) => m.isVariable).map (·.1)).eraseDups

/-- A use of each variable of the running program in `sc` whose value the block
reads: of the fields it reads alone, when others may have no value
(`Scope.partly`). -/
def usesOf (r : Reader) (sc : Scope) (block : List Stmt) : M (List Stmt) := do
  let places ← (sc.variables.filter fun x => (Stmt.blockReadsFirst x block).1).flatMapM fun x =>
    if sc.partly x then partPlaces r sc ((Stmt.blockPartsFirst [] block).1.filter (·.1 == x)) else pure [.var x]
  pure (places.map fun p => .discard (.place p))

/-- Whether the statements end by raising an error. -/
def raises (ss : List Stmt) : Bool :=
  match ss.find? fun s => ends 100 [s] with
  | some (.expr _) => true
  | _ => false

/-- A new value of the type that the place `p` has, from a call that never
ends, in no path that runs. -/
def someValue (sc : Scope) (p : Place) : M (Option Expr) := do
  let some (t, _) ← typeWhere (← get).out sc.within sc.wrap .unknown (.place p) | return none
  let f ← freshName "never"
  modify fun st => { st with out := { st.out with
    funs := st.out.funs ++ [{ name := f, params := [], result := t, body := stubBody }] } }
  pure (some (.call f []))

/-- What stands for the branches `others`, which other values of the parameters
take, beside the branch `chosen`; `sc.next` follows each. It uses the values
that such a path still reads and the chosen one does not leave as they were. A
field that every path replaces gets a new value here too, so that the old one
is needed on none. The result of an initializer is whole where a path
returns. -/
def othersOf (r : Reader) (sc : Scope) (chosen : List Stmt) (others : List (List Stmt)) : M (List Stmt) := do
  if others.isEmpty then return []
  let changed := (Stmt.blockPartsFirst [] (chosen ++ sc.next)).2
  let given := (Stmt.blockPartsFirst [] (sc.wrap [])).2
  let paths := others.map fun b => (b, b ++ sc.next, Stmt.blockPartsFirst [] (b ++ sc.next))
  let mut uses : List Part := []
  let mut news : List Part := []
  for x in sc.variables do
    let mine (ps : List Part) := ps.filter (·.1 == x)
    let result := sc.within.params.any fun p => p.conv == .out && p.name == x
    let fields := (mine changed).filter (!·.2.isEmpty)
    let covers (sets : List Part) (p : Part) := (mine sets).any (·.2.isPrefixOf p.2)
    let kept := fields.filter fun p => paths.any fun (_, _, _, sets) => !covers sets p
    let replaced := fields.filter (!kept.contains ·)
    let named := paths.filter fun (b, _) => Stmt.blockNames x b || ends 100 chosen || !(mine changed).isEmpty
    let reads := named.flatMap fun (_, _, reads, _) => mine reads
    news := news ++ replaced.filter (!reads.contains ·)
    if sc.partly x then
      uses := uses ++ reads
      if result then
        for (_, path, _, sets) in paths do
          if !raises path then
            uses := uses ++ (if raises chosen then mine given else fields).filter (!covers sets ·)
    else if !replaced.isEmpty then uses := uses ++ reads
    else if !kept.isEmpty || named.any fun (_, path, _) => (Stmt.blockReadsFirst x path).1 then
      uses := uses ++ [(x, [])]
  let used ← partPlaces r sc uses
  let made ← (← partPlaces r sc news).filterMapM fun p => do pure ((← someValue sc p).map (.assign p))
  pure (used.map (fun p => .discard (.place p)) ++ made)

/-- A condition that is false, but not known to be before the program runs. -/
def neverTaken : Expr := .binary .eq (.num (.ofInt (.int .int) 0)) (.num (.ofInt (.int .int) 1))

/-- The scope inside a statement whose block `around` puts there. -/
def Scope.inside (sc : Scope) (around : List Stmt → Stmt) : Scope :=
  { sc with wrap := fun rest => sc.wrap [around rest], around := sc.names.length }

/-- The value of the condition `c` of compile-time code. -/
def truth (r : Reader) (sc : Scope) (c : Expr) : M Bool := do
  let sc := { sc with static := true }
  let c' ← r.expr sc c
  if let some b := (plainNorm c').truth? then return b
  match ← valueOf r sc .unknown c' with
  | .value e _ => match (plainNorm e).truth? with
    | some b => pure b
    | none => outside "a condition that is no number and no `Bool`"
  | _ => reject sc (.typeMismatch .bool .unknown)

/-- An arm of a `comptime if`: the number of its condition, the condition, and
its body. -/
abbrev Arm := Nat × Expr × List Stmt

/-- The arms of the `comptime if` with the condition `c`, whose number is `n`:
an `elif` is an arm too, and `else` is the last block. -/
def armsOf : Nat → Nat → Expr → List Stmt → List Stmt → List Arm × List Stmt
  | 0, n, c, a, b => ([(n, c, a)], b)
  | k + 1, n, c, a, b => match b with
    | [.ifElse (.call "$at" [.int m, .call "$ctif" [d]]) a' b'] =>
      let (arms, last) := armsOf k m.toNat d a' b'
      ((n, c, a) :: arms, last)
    | _ => ([(n, c, a)], b)

/-- The arm that runs, and the others that a path of the declaration may take:
none whose condition is known to be false, and none after one that is known to
be true. -/
def chooseArm (r : Reader) (sc : Scope) : List Arm × List Stmt → M (List Stmt × List (List Stmt))
  | ([], last) => pure (last, [])
  | ((n, c, body) :: arms, last) => do
    let known ← decided? (some n) none
    if ← truth r sc c then
      let rec rest : List Arm → M (List (List Stmt))
        | [] => pure [last]
        | (n, _, b) :: arms => do
          match ← decided? (some n) none with
          | some true => pure [b]
          | some false => rest arms
          | none => (b :: ·) <$> rest arms
      let others ← if known.isSome then pure [] else rest arms
      pure (body, others)
    else
      let (chosen, others) ← chooseArm r sc (arms, last)
      pure (chosen, if known.isSome then others else body :: others)

/-- The values that a `comptime for` visits, each with its type. -/
def visited (r : Reader) (sc : Scope) (e : Expr) : M (List Meaning) := do
  let sc := { sc with static := true }
  if let .call "range" args := e then
    if (sc.names.lookup "range").isNone then
      let ns ← args.mapM fun a => do
        match ← r.meaning sc .int a with
        | .value e _ => match (plainNorm e).int? with
          | some n => pure n
          | none => outside "a range that is no range of `Int`s"
        | _ => reject sc (.typeMismatch .int .unknown)
      let (a, b, s) ← match ns with
        | [b] => pure (0, b, 1)
        | [a, b] => pure (a, b, 1)
        | [a, b, s] => pure (a, b, s)
        | _ => reject sc (.arityMismatch "range" 3 ns.length)
      if s == 0 then outside "a range with the step 0"
      let count := if s > 0 then (b - a + s - 1) / s else (a - b - s - 1) / (-s)
      return (List.range count.toNat).map fun (k : Nat) => .value (typed .int (.int (a + s * (k : Nat)))) .int
  match ← r.meaning sc .unknown e with
  | .value (.list _ es) (.list u) | .value (.list _ es) (.array u _) =>
    pure (es.map fun e => .value (typed u e) u)
  | _ => outside "a `comptime for` over anything but a range, a list or an array"

/-- The loop that stands for a `comptime for` with the bodies `rounds`, whose
counter is `k`. -/
def roundsLoop (k : Name) (rounds : List (List Stmt)) (unread : List Stmt) : List Stmt :=
  let at_ : Expr := .place (.var k)
  let body : List (Nat × List Stmt) → List Stmt := fun rs =>
    rs.foldr (init := []) fun (i, ss) rest => [.ifElse (.binary .eq at_ (.int (i + 1))) ss rest]
  if rounds.isEmpty then unread else
    [.decl k .int (some (.int 0)),
      .whileLoop (.binary .lt at_ (.int rounds.length))
        (.assign (.var k) (.binary .add at_ (.int 1)) :: body (rounds.zipIdx.map fun (ss, i) => (i, ss)))]

/-- Reads the `def` with the head `h` and the body `body` inside the function
around `sc`: a plain function with no capture list, and else the statements
that make a closure. -/
def nestedStep (r : Reader) (sc : Scope) (h : NestedHead) (body : List Stmt) : M Read := do
  match h.captures with
  | none | some [] =>
    let g ← declarePlain r sc h (.inl body)
    pure { out := [], scope := { sc with names := (h.name, .nested g) :: sc.names } }
  | some list => makeClosure r sc h list body

/-- Reads a statement with `read`, with a use after it of each variable that
the closures in it refer to, unless a call passes it: any use of a closure
is one of those. -/
def keeping (sc : Scope) (read : M Read) : M Read := do
  let st ← get
  set { st with kept := [] }
  let done ← read
  let places := (← get).kept.map (·.2)
  modify fun st' => { st' with kept := st.kept }
  if places.isEmpty then return done
  let uses := usesAt sc places
  pure (if done.goesOn then { done with out := done.out ++ uses, scope := uses.foldl Scope.after done.scope }
    else { done with out := uses ++ done.out })

/-- One step of the reading of a statement. -/
def stmtStep (r : Reader) (sc : Scope) (s : Stmt) : M Read := do
  let simple (s : Stmt) : Read := { out := [s], scope := sc.after s, goesOn := !(ends 1 [s]) }
  match s with
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => pure (simple s)
  | .decl x t init =>
    if let some c := constName? x then
      let n := (← get).fresh
      modify fun st => { st with fresh := n + 1 }
      let ms := constMeanings s!"${n}." sc.names sc.within sc.wrap c t (init.getD (.bool false))
      return { out := [], scope := { sc with names := ms ++ sc.names } }
    if (sc.names.lookup x) matches some (.held _) then reject sc (.duplicate x)
    let init := init.map (withTypes t)
    let t ← r.ty { sc with static := true, open_ := init.isSome } t
    let init ← init.mapM (if t == .int then asInt r sc else r.expr sc)
    let read := simple (.decl x t init)
    pure { read with scope := read.scope.dynamics [x] }
  | .refDecl x e =>
    if let .place p := e then
      if (← r.known sc p) matches some (.value ..) then reject sc (.escapingReference x)
    let e ← r.expr sc e
    -- A reference to a new closure is a variable that holds it.
    let closures := (← get).closures
    let made := match e with
      | .call c _ => closures.any (·.1 == c)
      | _ => false
    let read := simple (if made then .decl x .unknown (some e) else .refDecl x e)
    pure { read with scope := read.scope.dynamics [x] }
  | .assign p e => do
    match ← r.known sc p with
    | some (.value ..) | some (.family _) => reject sc (.immutablePlace p)
    | some .uncaptured => let _ ← use r sc (placeRoot p) .uncaptured
    | _ => pure ()
    pure (simple (.assign (← r.place sc p) (← r.expr sc e)))
  | .expr (.call "$ctassert" (c :: _)) => do
    unless ← truth r sc c do reject sc (.violatedConstraint .bool "comptime assert")
    pure { out := [], scope := sc }
  | .expr (.call f [.place p, e]) => do
    if augOps.any (·.1 == f) then
      if let some m ← r.known sc p then
        -- A value or a type is no variable, so nothing changes it.
        unless m.isVariable do reject sc (.immutablePlace p)
    pure (simple (.expr (← r.expr sc (.call f [.place p, e]))))
  | .expr e@(.place p) => do
    let e ← r.expr sc e
    -- The name of a closure alone is no use of it, and one that nothing uses
    -- has no variable.
    let alone ← match p with
      | .var x => match sc.names.lookup x with
        | some m => if !m.isVariable then pure false else match ← typeOf sc e with
          | some (.struct s) => pure ((← get).closures.lookup s).isSome
          | _ => pure false
        | none => pure (← r.known sc p).isNone
      | _ => pure false
    if alone && !(← get).checking then
      modify fun st => { st with kept := [] }
      return { out := [], scope := sc }
    pure (simple (.expr e))
  | .expr e => do pure (simple (.expr (← r.expr sc e)))
  -- What nothing uses is not computed.
  | .discard (.call "$ct" _) => pure { out := [], scope := sc }
  | .discard e => do
    if let .place p := e then
      if (← r.known sc p) matches some (.value ..) then return { out := [], scope := sc }
    pure (simple (.discard (← r.expr sc e)))
  | .print es => do pure (simple (.print (← es.mapM (r.expr sc))))
  | .ret e => do pure { simple (.ret (← e.mapM (if sc.within.result == .int then asInt r sc else r.expr sc))) with goesOn := false }
  | .ifElse (.call "$def" head) body _ => do
    let some h := NestedHead.ofExprs? head | outside "a function with a head that no text gives"
    nestedStep r sc h body
  | .ifElse (.call "$at" [.int n, .call "$ctif" [c]]) a b => do
    let (chosen, others) ← chooseArm r sc (armsOf 10000 n.toNat c a b)
    let body ← r.block (sc.inside fun rest => .ifElse (.bool true) rest []) chosen
    -- Another branch may go on where the chosen one does not.
    let uses ← othersOf r sc chosen others
    if body.isEmpty && uses.isEmpty then return { out := [], scope := sc }
    let s : Stmt := if uses.isEmpty then .ifElse (.bool true) body [] else
      .ifElse neverTaken (uses ++ stubBody) (if body.isEmpty then [.pass] else body)
    pure { out := [s], scope := sc.after s, goesOn := !(ends 100 [s]) }
  | .ifElse c a b => do
    let (n, c) := numberOf c
    let c' ← r.expr sc c
    let block (cond : Expr) (ss : List Stmt) : M (List Stmt) := do
      if ss.isEmpty then return []
      let ss ← r.block (sc.inside fun rest => .ifElse cond rest []) ss
      pure (if ss.isEmpty then [.pass] else ss)
    let s : Stmt ← match ← decided? n (plainNorm c' true).truth? with
      | some true => pure (.ifElse (.bool true) (← block c' a) [])
      | some false => pure (.ifElse (.bool true) (← block c' b) [])
      | none => pure (.ifElse c' (← block c' a) (← block c' b))
    let s := match s with
      | .ifElse c [] b => .ifElse c [.pass] b
      | s => s
    pure { out := [s], scope := sc.after s, goesOn := !(ends 100 [s]) }
  | .whileLoop (.call "$ctfor" [source]) (.decl x _ _ :: body) => do
    let values ← visited r sc source
    let k ← freshName "round"
    let inner := { sc.inside fun rest => .ifElse (.bool true) rest [] with next := s :: sc.next }
    let rounds ← values.mapM fun m => do
      let ss ← r.block { inner with names := (x, m) :: inner.names } body
      pure (if ss.isEmpty then [Stmt.pass] else ss)
    let out := roundsLoop k rounds (← usesOf r sc body)
    pure { out, scope := out.foldl Scope.after sc }
  | .whileLoop c body => do
    match c, body with
    | .call f [source], .decl x t none :: rest =>
      if (loopBinding? f).isSome then
        let source ← r.expr sc source
        let head : Stmt := .decl x t none
        let inner := (sc.inside fun rest => .whileLoop (.call f [source]) (head :: rest)).dynamics [x]
        let inner := { inner with next := s :: sc.next }
        let body ← r.block inner rest
        let s : Stmt := .whileLoop (.call f [source]) (head :: (if body.isEmpty then [.pass] else body))
        return { out := [s], scope := sc.after s }
    | _, _ => pure ()
    let (n, c) := numberOf c
    let c' ← r.expr sc c
    let st ← get
    if st.checking then decide_ n (norm st.table true c').truth?
    else if (← decided? n (plainNorm c' true).truth?) == some false then
      return { out := [], scope := sc }
    let body ← r.block { sc.inside fun rest => .whileLoop c' rest with next := s :: sc.next } body
    let s : Stmt := .whileLoop c' (if body.isEmpty then [.pass] else body)
    pure { out := [s], scope := sc.after s, goesOn := !(ends 1 [s]) }

/-- What a run computes at compile time in the statements `ss`, which follow a
`return` in the chosen branch of a `comptime if`: the claims, and the
conditions with what they choose. -/
def computeRest (r : Reader) : Nat → Scope → List Stmt → M Unit
  | 0, _, _ => pure ()
  | _, _, [] => pure ()
  | n + 1, sc, s :: rest => do
    let sc ← match s with
      | .expr (.call "$ctassert" _) => pure (← stmtStep r sc s).scope
      | .ifElse (.call "$at" [_, .call "$ctif" [c]]) a b => do
        computeRest r n sc (if ← truth r sc c then a else b)
        pure sc
      | .decl x .. =>
        if (constName? x).isSome then pure (← stmtStep r sc s).scope else pure (sc.dynamics [x])
      | .refDecl x _ => pure (sc.dynamics [x])
      | _ => pure sc
    computeRest r n sc rest

/-- One step of the reading of a block. -/
def blockStep (r : Reader) : Scope → List Stmt → M (List Stmt)
  | _, [] => pure []
  | sc, s :: rest => do
    let read ← keeping sc (stmtStep r { sc with next := rest ++ sc.next } s)
    if read.goesOn then return read.out ++ (← blockStep r { read.scope with next := sc.next } rest)
    if s matches .ifElse (.call "$at" [_, .call "$ctif" _]) .. then computeRest r 10000 read.scope rest
    pure read.out

end MojoGrimoire.Comptime
