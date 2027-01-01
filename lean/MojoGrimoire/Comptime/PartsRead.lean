import MojoGrimoire.Comptime.Decided
import MojoGrimoire.Comptime.Meaning

/-!
Which parts of a variable statements read before they give them a value.

A variable of a struct type may hold values in some of its fields only: in an
initializer, where each field gets its value on its own, after `var p: P`, or
once `p.a^` moved one out. What a branch reads of such a variable is told by
its parts (`tests/sweep/comptime-if/README.md`), and so is what the other
branches of a `comptime if` need beside the chosen one.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A variable with a path of fields: a part of its value. -/
abbrev Part := Name × Path

/-- Whether the place is a variable or a field of one, with no call and no
element on the way. -/
def Place.isPart : Place → Bool
  | .var _ => true
  | .field p _ => Place.isPart p
  | _ => false

mutual
/-- The parts of variables that reading the place reads. -/
def Place.partsRead : Place → List Part
  | .var x => [(x, [])]
  | .field p f => if Place.isPart p then [splitPlace (.field p f)] else Place.partsRead p
  | .index p i => Place.partsRead p ++ Expr.partsRead i
  | .deref _ e => Expr.partsRead e
  | .transferred p => Place.partsRead p

/-- The parts of variables that the expression reads. -/
def Expr.partsRead : Expr → List Part
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []
  | .place p | .transfer p | .copy p => Place.partsRead p
  | .call f es => (f, []) :: Expr.listPartsRead es
  | .list _ es | .listInit _ es => Expr.listPartsRead es
  | .method p _ es => Place.partsRead p ++ Expr.listPartsRead es
  | .callValue _ c es => Expr.partsRead c ++ Expr.listPartsRead es
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.partsRead a
  | .binary _ a b => Expr.partsRead a ++ Expr.partsRead b

/-- The parts of variables that the expressions read. -/
def Expr.listPartsRead : List Expr → List Part
  | [] => []
  | e :: es => Expr.partsRead e ++ Expr.listPartsRead es
end

/-- The parts among `ps` that hold what they held before: none that lies in
one of the parts `set`, which have a new value, or holds one. -/
def unset (set ps : List Part) : List Part :=
  ps.filter fun (x, p) => !set.any fun (y, q) => x == y && (q.isPrefixOf p || p.isPrefixOf q)

mutual
/-- The parts of variables whose value from before the statement it reads, and
those that have a new value after it on every path, with those of `set`. -/
def Stmt.partsFirst (set : List Part) : Stmt → List Part × List Part
  | .assign p e =>
    if Place.isPart p then (unset set (Expr.partsRead e), splitPlace p :: set)
    else (unset set (Expr.partsRead e ++ Place.partsRead p), set)
  | .decl x _ e => (unset set ((e.map Expr.partsRead).getD []), (x, []) :: set)
  | .refDecl x e => (unset set (Expr.partsRead e), (x, []) :: set)
  | .expr e | .discard e => (unset set (Expr.partsRead e), set)
  | .print es => (unset set (Expr.listPartsRead es), set)
  | .ret e => (unset set ((e.map Expr.partsRead).getD []), set)
  | .drop p | .dropIfPresent p => (unset set (Place.partsRead p), set)
  | .pass | .loopExit _ => ([], set)
  | .ifElse (.bool true) a _ => Stmt.blockPartsFirst set a
  | .ifElse c a b =>
    let (r, k) := Stmt.blockPartsFirst set a
    let (r', k') := Stmt.blockPartsFirst set b
    (unset set (Expr.partsRead c) ++ r ++ r', k.filter k'.contains)
  | .whileLoop c body => (unset set (Expr.partsRead c) ++ (Stmt.blockPartsFirst set body).1, set)

/-- The parts whose value from before the statements they read, and those that
have a new value after them (`Stmt.partsFirst`). -/
def Stmt.blockPartsFirst (set : List Part) : List Stmt → List Part × List Part
  | [] => ([], set)
  | s :: ss =>
    let (r, k) := Stmt.partsFirst set s
    if ends 100 [s] then (r, k) else
      let (r', k') := Stmt.blockPartsFirst k ss
      (r ++ r', k')
end

mutual
/-- Whether the place moves a part of the variable `x` out. -/
def Place.opens (x : Name) : Place → Bool
  | .var _ => false
  | .field p _ => Place.opens x p
  | .index p i => Place.opens x p || Expr.opens x i
  | .deref _ e => Expr.opens x e
  | .transferred p => (splitPlace p).1 == x || Place.opens x p

/-- Whether the expression moves a part of the variable `x` out. -/
def Expr.opens (x : Name) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .transfer p => (splitPlace p).1 == x || Place.opens x p
  | .place p | .copy p => Place.opens x p
  | .call _ es | .list _ es | .listInit _ es => Expr.listOpens x es
  | .method p _ es => Place.opens x p || Expr.listOpens x es
  | .callValue _ c es => Expr.opens x c || Expr.listOpens x es
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.opens x a
  | .binary _ a b => Expr.opens x a || Expr.opens x b

/-- Whether one of the expressions moves a part of the variable `x` out. -/
def Expr.listOpens (x : Name) : List Expr → Bool
  | [] => false
  | e :: es => Expr.opens x e || Expr.listOpens x es
end

mutual
/-- Whether the statement leaves the variable `x` with parts that have no
value: it declares it without one, or moves a part out. -/
def Stmt.opens (x : Name) : Stmt → Bool
  | .decl y _ none => x == y
  | .decl _ _ (some e) | .assign _ e | .refDecl _ e | .expr e | .discard e => Expr.opens x e
  | .print es => Expr.listOpens x es
  | .ret e => e.any (Expr.opens x)
  | .ifElse c a b => Expr.opens x c || Stmt.blockOpens x a || Stmt.blockOpens x b
  | .whileLoop c body => Expr.opens x c || Stmt.blockOpens x body
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => false

/-- Whether one of the statements leaves the variable `x` with parts that have
no value (`Stmt.opens`). -/
def Stmt.blockOpens (x : Name) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.opens x s || Stmt.blockOpens x ss
end

/-- Whether some fields of the variable `x` may have no value in `sc`: it is
the result of an initializer, was declared without a value, or gave a field
away. -/
def Scope.partly (sc : Scope) (x : Name) : Bool :=
  sc.within.params.any (fun p => p.conv == .out && p.name == x) || Stmt.blockOpens x (sc.wrap [])

/-- The place of the variable `x` in the running program: a closure holds what it captured (`Meaning.held`). -/
def Scope.placeOf (sc : Scope) (x : Name) : Place :=
  match sc.names.lookup x with
  | some (.held p) => p
  | _ => .var (sc.real x)

/-- The parts `ps` of variables as places, but for the constants of a type,
which are no part of a value. -/
def partPlaces (r : Reader) (sc : Scope) (ps : List Part) : M (List Place) := do
  let read ← ps.eraseDups.filterM fun (x, p) => do
    pure !((← r.known sc (p.foldl Place.field (.var x))) matches some (.value ..))
  pure (read.map fun (x, p) => p.foldl Place.field (sc.placeOf x))

/-- The variables of the running program in `sc`. -/
def Scope.variables (sc : Scope) : List Name :=
  ((sc.names.filter fun (_, m) => m.isVariable).map (·.1)).eraseDups

/-- The owned arguments of each `*a: *Ts` in `sc` whose name `reads` holds of,
the last one first. -/
def packReads (sc : Scope) (reads : Name → Bool) : List Place :=
  (sc.names.flatMap fun
    | (x, .pack p n _) => if p.conv == .owned && reads x then (packPlaces p n).reverse else []
    | _ => []).eraseDups

/-- A use of each variable of the running program in `sc` whose value the block
reads: of the fields it reads alone, when others may have no value
(`Scope.partly`). -/
def usesOf (r : Reader) (sc : Scope) (block : List Stmt) : M (List Stmt) := do
  let places ← (sc.variables.filter fun x => (Stmt.blockReadsFirst x block).1).flatMapM fun x =>
    if sc.partly x then partPlaces r sc ((Stmt.blockPartsFirst [] block).1.filter (·.1 == x)) else pure [sc.placeOf x]
  pure ((places ++ packReads sc fun x => (Stmt.blockReadsFirst x block).1).map fun p => .discard (.place p))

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
  let packs := packReads sc fun x => paths.any fun (b, path, _) =>
    (Stmt.blockNames x b || ends 100 chosen) && (Stmt.blockReadsFirst x path).1
  pure ((used ++ packs).map (fun p => .discard (.place p)) ++ made)

end MojoGrimoire.Comptime
