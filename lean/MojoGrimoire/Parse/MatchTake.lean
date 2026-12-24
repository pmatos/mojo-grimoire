import MojoGrimoire.Parse.PatternTests
import MojoGrimoire.Parse.Conditionals

/-!
How a case takes the value that it matches apart (#1810).

A subject that is a new value, or `x^`, belongs to the match. A case of it
that has no `if` clause and whose names are all `var` moves each named part
into its variable, where any other case copies it. The parts of a tuple, and
what a case of a `union` holds, move out one after the other, and then those
that no name stands for die. The fields of a struct that no name needs die in
it. An `Optional` gives its value away. A `var a` for the whole value is the
subject itself under another name.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether the pattern `p` binds a name. -/
def patternBinds : Expr → Bool
  | .call f ps => (BindingKind.all.any (·.callee == f)) ||
      !(f == "$equals" || f == "$value" || f == "$member") && anyBinds ps
  | _ => false

/-- Whether one of the patterns `ps` binds a name. -/
def anyBinds : List Expr → Bool
  | [] => false
  | p :: ps => patternBinds p || anyBinds ps
end

/-- The parts of a value of the type `t` at `p` that the pattern `e` looks
into, each with its pattern and its type, and whether the value gives them
away one after the other: a struct does not, but keeps the fields that no
name needs. -/
def patternParts (prog : Program) (p : Place) (t : Ty) (e : Expr) : Bool × List (Expr × Place × Ty) :=
  match e with
  | .call "$tuple" ps =>
    (true, ps.zipIdx.map fun (q, i) => (q, .index p (.int i), (((tupleTypes? prog t).getD [])[i]?).getD .unknown))
  | .call "$struct" (_ :: args) => (false, args.filterMap fun
      | .call f [q] => (patternField? f).map fun x => (q, .field p x, (fieldOf prog t x).toOption.getD .unknown)
      | _ => none)
  | .call "$case()" (_ :: .str c :: ps) =>
    match caseTest prog p t c true with
    | .ok (_, held) => (true, ps.zip held)
    | .error _ => (true, [])
  | _ => (true, [])

/-- Whether the pattern `e` can take a value of the type `t` apart: each name
in it is a `var`, and none stands in alternatives, in a list, inside a value
of an `Optional` that is matched further, in a type with a destructor of
its own, or in a struct or a union that opts out of `Deinitable` (#2051). `fuel` bounds how deep the pattern nests. -/
def takesApart (prog : Program) : Nat → Ty → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, t, e =>
    if !patternBinds e then true else
    match e with
    | .call "$varname" _ => true
    | .call f _ =>
      let owns := match t with
        | .struct s => (findStruct prog s).any fun sd =>
          sd.deinit.isSome || (sd.optsOut "Deinitable" && (tupleTypes? prog t).isNone && (heldTy? prog t).isNone)
        | _ => false
      let (_, parts) := patternParts prog (.var "_") t e
      ["$tuple", "$struct", "$case()"].contains f && !owns &&
        ((heldTy? prog t).isNone || parts.all fun (q, _, _) => q matches .call "$varname" _) &&
        parts.all fun (q, _, u) => takesApart prog fuel u q
    | _ => false

/-- A number for the hidden variables that a statement declares where the
variables of `env` are in scope. Two blocks of a function where other variables
are in scope have different ones, so that each hidden variable has its own place
in the order of the declarations, in which values die. -/
def TyEnv.mark (env : TyEnv) : Nat :=
  let next (h k : Nat) : Nat := (h * 131 + k) % 1000000007
  env.vars.foldr (fun (x, _) h => x.foldl (fun h c => next h c.toNat) (next h 1)) 7

/-- The value of the part at `p`, moved out of the value that holds it. -/
def movedPart : Place → Expr
  | .index (.field p f) (.int 0) => if isHeldField f then .method (.field p f) "$takeFirst" [] else .transfer (.index (.field p f) (.int 0))
  | p => .transfer p

/-- Ends the fields of the struct of the type `t` in `p` that the pattern `e` of
it needs for no name, where they are. -/
def BodyScope.endFields (sc : BodyScope) (p : Place) (t : Ty) (e : Expr) : LowerM Unit := do
  let kept := (patternParts sc.prog p t e).2.filterMap fun (q, r, _) => if patternBinds q then some r else none
  for f in fieldNames sc.prog t do
    if !kept.contains (.field p f) then
      sc.emit (.decl (takenWhole (← get).env.mark) .unknown (some (.transfer (.field p f))))

/-- Takes the value of the type `t` in `p` apart by the pattern `e`, whose
names are `names`. `fuel` bounds how deep the pattern nests. -/
def BodyScope.takeApart (sc : BodyScope) (names : Nat → Name) : Nat → Place → Ty → Expr → LowerM Unit
  | 0, _, _, _ => pure ()
  | fuel + 1, p, t, e => do
    let (all, parts) := patternParts sc.prog p t e
    let target (q : Expr) : LowerM Name := match patternName? q with
      | some (_, i) => pure (names i)
      | none => return takenName (← get).env.mark
    if all then
      let moved ← parts.mapM fun (q, r, u) => do
        let x ← target q
        sc.emit (.decl x .unknown (some (movedPart r)))
        if q matches .call "$struct" _ && patternBinds q then sc.endFields (.var x) u q
        pure (q, x, u)
      for (q, x, u) in moved do
        if (patternName? q).isSome then pure ()
        else if patternBinds q then sc.takeApart names fuel (.var x) u q
        else sc.emit (.decl (takenName (← get).env.mark) .unknown (some (.transfer (.var x))))
    else
      for (q, r, u) in parts do
        if patternBinds q then
          let x ← target q
          sc.emit (.decl x .unknown (some (movedPart r)))
          if q matches .call "$struct" _ then sc.endFields (.var x) u q
          if (patternName? q).isNone then sc.takeApart names fuel (.var x) u q

/-- Takes the subject of the type `t` in `p` apart (`takeApart`), once it
stands under a hidden name, which leaves its own without a value. A name for
the whole takes it from there, and nothing moves either. -/
def BodyScope.takeWhole (sc : BodyScope) (names : Nat → Name) (p : Place) (t : Ty) (e : Expr) : LowerM Unit := do
  let whole := takenWhole (← get).env.mark
  sc.emit (.decl whole .unknown (some (.transfer p)))
  if let some (_, i) := patternName? e then sc.emit (.decl (names i) .unknown (some (.transfer (.var whole))))
  if e matches .call "$struct" _ then sc.endFields (.var whole) t e
  sc.takeApart names 64 (.var whole) t e

end MojoGrimoire.Parse
