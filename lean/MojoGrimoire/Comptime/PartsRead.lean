import MojoGrimoire.Comptime.Decided

/-!
Which parts of a variable statements read before they give them a value.

A variable of a struct type may hold values in some of its fields only: in an
initializer, where each field gets its value on its own, after `var p: P`, or
once `p.a^` moved one out. What a branch reads of such a variable is told by
its parts (`tests/sweep/comptime-if/README.md`).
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

end MojoGrimoire.Comptime
