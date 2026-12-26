import MojoGrimoire.Comptime.OpenVariables
import MojoGrimoire.Comptime.NestedDecorators
import MojoGrimoire.Comptime.Rounds
import MojoGrimoire.Comptime.LocalConstants
import MojoGrimoire.Comptime.ErrorExit
import MojoGrimoire.Comptime.PartsRead
import MojoGrimoire.Comptime.Updates
import MojoGrimoire.Comptime.Globals
import MojoGrimoire.Comptime.ExpectedMembers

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

/-- A condition that is false, but not known to be before the program runs. -/
def neverTaken : Expr := .binary .eq (.num (.ofInt (.int .int) 0)) (.num (.ofInt (.int .int) 1))

/-- The value of the condition `c` of compile-time code. A number or a `Bool` is
one itself, and of any other value it is what `Bool` gives. -/
def truth (r : Reader) (sc : Scope) (c : Expr) : M Bool := do
  let sc := { sc with static := true }
  let c' ← r.expr sc c
  if let some b := (plainNorm c').truth? then return b
  match ← valueOf r sc .unknown c' with
  | .value e t => match (plainNorm e).truth? with
    | some b => pure b
    | none =>
      -- A struct of the program is asked by its `__bool__`, which needs no trait.
      let own := match t with
        | .struct s => !isLibraryName s && !isTupleName s
        | _ => false
      match ← valueOf r sc .bool (if own then .call condCall [e, .bool true, .bool false] else .call "Bool" [e]) with
      | .value b _ => match (plainNorm b).truth? with
        | some b => pure b
        | none => outside "a condition that is no number and no `Bool`"
      | _ => reject sc (.typeMismatch .bool .unknown)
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
        | (n, c, b) :: arms => do
          match ← decided? (some n) none with
          -- No path takes the block after cases that cover every value.
          | some true => pure (if c matches .call "$covers" _ then [] else [b])
          | some false => rest arms
          | none => (b :: ·) <$> rest arms
      let others ← if known.isSome then pure [] else rest arms
      pure (body, others)
    else
      let (chosen, others) ← chooseArm r sc (arms, last)
      pure (chosen, if known.isSome then others else body :: others)

/-- Reads the `def` with the head `h` and the body `body` inside the function
around `sc`: a plain function with no capture list, and else the statements
that make a closure. The error of an unknown decorator comes after it
(`placedHead`). -/
def nestedStep (r : Reader) (sc : Scope) (h : NestedHead) (body : List Stmt) : M Read := do
  let (h, fault) ← placedHead sc (← openedHead sc h)
  knownOrigins sc h
  match h.captures.getD [] with
  | [] =>
    -- A variable of the function around it is out of reach for its result too.
    if !(outerNames sc h).isEmpty then return ← closed h fault []
    let g ← declarePlain r sc h (.inl body)
    pure { out := fault, scope := { sc with names := (h.name, .nested g) :: sc.names } }
  | list => closed h fault list
where
  closed (h : NestedHead) (fault : List Stmt) (list : List Capture) : M Read := do
    let done ← makeClosure r sc h list body
    pure { done with out := done.out ++ fault }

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

/-- The place `p` that an assignment writes. Its last step is the setter's
alone, whatever the getter of the same part is (`placeStep`). -/
def writtenPlace (r : Reader) (sc : Scope) (p : Place) : M Place := do
  let some part ← openPart? r sc p | return ← r.place sc p
  if !(← part.kind r sc (Print.exprText 0 (.place p))).1 then return ← r.place sc p
  match p with
  | .index q i => pure (.index (← r.place sc q) (← r.expr sc i))
  | .field q x => pure (.field (← r.place sc q) x)
  | p => r.place sc p

/-- The block `ss` of a handler with the variable of its error first, before the
checks of what the type of the handler needs. -/
def errorFirst (ss : List Stmt) : List Stmt :=
  match ss.span fun s => !(s matches .decl _ _ (some (.call "$caught" _))) with
  | (checks, x :: rest) => x :: checks ++ rest
  | _ => ss

/-- One step of the reading of a statement. -/
def stmtStep (r : Reader) (sc : Scope) (s : Stmt) : M Read := do
  let simple (s : Stmt) : Read := { out := [s], scope := sc.after s, goesOn := !(ends 1 [s]) }
  match s with
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => pure (simple s)
  | .decl x t init =>
    -- A constant is computed only where something uses it.
    match (if (constName? x).isSome then none else init) with
    | some (.transfer q) =>
      if let some m@(.pack p ..) ← r.known sc q then
        if p.conv != .owned then reject sc (.immutablePlace q)
        return { out := [], scope := { sc with names := (x, m) :: sc.names } }
    | some (.place q) =>
      if (← r.known sc q) matches some (.pack ..) then reject sc (.implicitCopy (.struct "VariadicPack"))
    | _ => pure ()
    if let some c := constName? x then
      return { out := [], scope := { sc with names := (← localConstant sc c t init) ++ sc.names } }
    if (sc.names.lookup x) matches some (.held _) then reject sc (.duplicate x)
    let init := init.map (withTypes t)
    let t := expectedOf t init
    let init_ := init
    if let some e := init then
      refuseFixed r sc t e
      refuseOther r sc t e
    let written := t
    let (t, init) ← match init with
      | none => do pure (← r.ty { sc with static := true } t, none)
      | some e => (fun (t, e) => (t, some e)) <$> openVariable r sc t e
    if isLiteralType t then
      let some e := init | outside "a variable of the type of a literal with no value"
      unless isValueOf e t do reject sc (.typeMismatch t .unknown)
      return { out := [], scope := { sc with names := (x, .value e t) :: sc.names } }
    let read := simple (.decl x t init)
    let isText := t == .unknown && (← init_.elim (pure false) (isText r sc))
    let texts := if isText then x :: sc.texts else sc.texts.filter (· != x)
    pure { read with
      out := if sc.nestedHere x then .decl x .int none :: read.out else read.out
      scope := ← withSeen r { read.scope.dynamics [x] with texts } x written init_ init }
  | .refDecl x e =>
    if let .place p := e then
      match ← r.known sc p with
      | some (.value v _) =>
        unless v matches .place _ do
          return { simple (.expr (.call (← markedUse sc v (.escapingReference x)) [])) with scope := sc.dynamics [x] }
      | some m@(.pack ..) => return { out := [], scope := { sc with names := (x, m) :: sc.names } }
      | _ => pure ()
    let e' ← match e with
      | .call "$typed" [.list t [], e] => do
        let (t, e) ← openVariable r sc t e
        pure (.call "$typed" [.list t [], e])
      | e => r.expr sc e
    -- A reference to a new closure is a variable that holds it.
    let closures := (← get).closures
    let made := match e' with
      | .call c _ => closures.any (·.1 == c)
      | _ => false
    let read := simple (if made then .decl x .unknown (some e') else .refDecl x e')
    pure { read with scope := read.scope.dynamics [x] }
  | .assign p e => do
    refuseAssigned r sc p e
    let known ← r.known sc p
    if let some (.value v t) := known then
      if isLiteralType t then
        unless isValueOf (← r.expr sc e) t do reject sc (.typeMismatch t .unknown)
        return { out := [], scope := sc }
      return simple (.expr (.call (← markedUse sc v (.immutablePlace p)) []))
    match known with
    | some (.family ..) | some (.pack ..) => reject sc (.immutablePlace p)
    | some .uncaptured => let _ ← use r sc (placeRoot p) .uncaptured
    | _ => pure ()
    if let some part ← openPart? r sc p true then
      return simple (.expr (← partCall r sc part (Print.exprText 0 (.place p)) (some e)))
    let p ← writtenPlace r sc p
    let e ← r.expr sc e
    if let some t ← literalPlace? sc p then unless isValueOf e t do reject sc (.typeMismatch t .unknown)
    pure (simple (.assign p e))
  | .expr (.call "$ctassert" (c :: _)) => do
    unless ← truth r sc c do reject sc (.violatedConstraint .bool "comptime assert")
    pure { out := [], scope := sc }
  | .expr (.call "$beyond" [.str what]) => outside what
  | .expr (.call "$fits" [e, p]) => do
    checkFits r sc e p
    pure { out := [], scope := sc }
  | .expr (.call f [.place p, e]) => do
    if augOps.any (·.1 == f) then
      if let some t ← literalPlace? sc p then reject sc (.typeMismatch t .int)
      match ← r.known sc p with
      | some (.value v t) =>
        if isLiteralType t then reject sc (.typeMismatch t .int)
        return simple (.expr (.call (← markedUse sc v (.immutablePlace p)) []))
      -- A type is no variable, so nothing changes it.
      | some m => unless m.isVariable do
        return simple (.expr (.call f [.place (← r.place sc p), ← r.expr sc e]))
      | none => if (← numberDType? sc p).isSome then return simple (.expr (← erroneous sc (.immutablePlace p)))
      if let some out ← updateStep r sc f p e then return { out, scope := out.foldl Scope.after sc }
    pure (simple (.expr (← r.expr sc (.call f [.place p, e]))))
  | .expr e@(.place p) => do
    -- A type alone does nothing.
    if ← isNoValue r sc e then return { out := [], scope := sc }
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
  | .expr e => do
    if ← isNoValue r sc e then return { out := [], scope := sc }
    pure (simple (.expr (← r.expr sc e)))
  -- What nothing uses is not computed.
  | .discard (.call "$ct" _) => pure { out := [], scope := sc }
  | .discard e => do
    if let some (q, .pack p n _) ← heldBy? r sc e then
      if p.conv != .owned then
        if e matches .transfer _ then reject sc (.immutablePlace q)
        return { out := [], scope := sc }
      let uses := (packPlaces p n).reverse.map fun q => Stmt.discard (.place q)
      return { out := uses, scope := uses.foldl Scope.after sc }
    if let .place p := e then
      if let some (.value v _) ← r.known sc p then
        unless v matches .place _ do
          if ← isCheck v then addExtra (.expr v)
          return { out := [], scope := sc }
    pure (simple (.discard (← r.expr sc e)))
  | .print es => do
    let es ← writtenArgs r sc es
    for e in es do
      if ← isNoValue r sc e then reject sc (.notPrintable .unknown)
      -- An error of the member itself waits for the arguments before it.
      if let .place p := e then if let .ok (some (.value _ t), _) := (r.known sc p).run (← get) then
        if t == lengthTy then reject sc (.notPrintable t)
    let es ← es.mapM (r.expr sc)
    -- What only another trait asks of the member is not known of this value.
    for e in es do
      if (← lackedBy r sc e).contains "Writable" then reject sc (.notPrintable ((← typeOf sc e).getD .unknown))
    pure (simple (.print es))
  | .ret e => do
    if let some e := e then
      refuseFixed r sc (seenAs sc "").1 e
      refuseOther r sc (seenAs sc "").1 e
    pure { simple (.ret (← e.mapM (r.expr sc))) with goesOn := false }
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
    let block (cond : Expr) (ss : List Stmt) (around : List Stmt → Stmt := (.ifElse cond · [])) : M (List Stmt) := do
      if ss.isEmpty then return []
      let ss ← r.block (sc.inside around) ss
      pure (if ss.isEmpty then [.pass] else if c matches .call "$except" _ then errorFirst ss else ss)
    let s : Stmt ← match ← decided? n (plainNorm c' true).truth? with
      | some true => pure (.ifElse (.bool true) (← block c' a) [])
      | some false => pure (.ifElse (.bool true) (← block c' b) [])
      | none => do
        let a ← block c' a
        -- What a handler catches has the type of the errors before it (#1918).
        let handles := c matches .call "$try" _ | .call "$except" _
        pure (.ifElse c' a (← if handles then block c' b (.ifElse c' a) else block c' b))
    let s := match s with
      -- The rounds of a `comptime for` with no values are no loop.
      | .ifElse (.call "$else" []) a b =>
        if a.getLast? matches some (.whileLoop ..) then s else .ifElse (.bool true) (a ++ b) []
      | .ifElse c [] b => .ifElse c [.pass] b
      | s => s
    let s ← withErrorExit r sc s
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
        if let some (q, m) ← heldBy? r sc source then
          if m matches .pack .. | .types .. then reject sc (.missingMethod (.struct (placeRoot q)) "__iter__")
        let source ← r.expr sc source
        if let some s := loopError? source then return { out := [s], scope := sc }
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
`return` in the chosen branch of a `comptime if`: the claims, the
conditions with what they choose, and the values asked for by `comptime (e)`. -/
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
      | .expr e => do
        if (Expr.callNames e).contains ctValueCall then let _ ← stmtStep r sc s
        pure sc
      | _ => pure sc
    computeRest r n sc rest

/-- What the statement `s` stands for when it is a `match` of a type: a chain
of `comptime if`, as a type has no value (#1810). -/
def matchOfType? (r : Reader) (sc : Scope) (s : Stmt) : M (Option (List Stmt)) := do
  let .ifElse (.call "$at" [.int n, .call "$match" [e]]) cases _ := s | return none
  unless ← isNoValue r sc e do return none
  pure (some ((typeChain e cases).run n.toNat).1)

/-- One step of the reading of a block. -/
def blockStep (r : Reader) : Scope → List Stmt → M (List Stmt)
  | _, [] => pure []
  | sc, s :: rest => do
    if let some chain ← matchOfType? r sc s then return ← r.block sc (chain ++ rest)
    let (read, places) ← withPlaces (keeping sc (withMembers r (stmtStep r) { sc with next := rest ++ sc.next } s))
    let read := { read with out := places ++ read.out }
    if read.goesOn then return read.out ++ (← blockStep r { read.scope with next := sc.next } rest)
    if s matches .ifElse (.call "$at" [_, .call "$ctif" _]) .. then computeRest r 10000 read.scope rest
    pure read.out

end MojoGrimoire.Comptime
