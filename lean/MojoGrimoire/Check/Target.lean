import MojoGrimoire.Check.Expr

/-!
What an assignment may not change (#431). A name that no variable in scope
hides, and that names a struct or a function of the program, or a name of
the standard library's prelude (`builtinName`) that the program does not
hide with a struct or a function of its own, is a declaration rather than a
place: an assignment to it is `immutablePlace` before its value, as the
compiler reports "expression must be mutable in assignment". So is an
assignment to a subscript of a prelude name, once each index expression's
own error is reported and before the index's misfit or the value: the
compiler types a place from its variable outward, and checks an index once
the place it indexes is typed. A subscript of a prelude value whose type
has no subscript, such as `None[0] = 1`, is `notAList` before its indices
(#890).

A subscript whose root is a struct of the program, a field of a
declaration, and a transfer are left to the checks that report their own
error: a member that a struct of the program lacks
(`rejectLackedMember`, #1037), and otherwise a message that the compiler
gives without a class here, but for a field of a type or a trait of the
prelude. A field of `List` is reported when typing the place
(`unknownName`, #1039). Other prelude names follow #891.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The name a place starts from, if every step from it is a subscript;
`none` through a field or a transfer. -/
def indexRoot : Place → Option Name
  | .var x => some x
  | .index q _ => indexRoot q
  | _ => none
termination_by p => sizeOf p

/-- Checks the index expressions of a place rooted in a declaration, from
the innermost out, without their misfit or a later pass's errors. -/
def checkIndexExprs (prog : Program) : Place → CheckM Unit
  | .var _ => pure ()
  | .index q i => do checkIndexExprs prog q; let _ ← checkExprAs prog false i
  | _ => pure ()
termination_by p => sizeOf p

/-- Whether the name `x`, with no variable in scope, names a declaration
that an assignment may not change: a struct or a function of the program, a
module, or a name of the standard library's prelude, `List` among them, that the
program does not hide with a struct or a function of its own. -/
def declarationTarget (prog : Program) (x : Name) : Bool :=
  (findStruct prog x).isSome || (findFun prog x).isSome || isModuleName x || builtinName prog x ||
    x == "List"

/-- Whether `e` is the value `x op e'` that the augmented assignment
`x op= e'` stands for, `op` one of `+`, `-` and `*`. -/
def augmentsSelf (x : Name) : Expr → Bool
  | .binary op (.place (.var y)) _ => y == x && [BinOp.add, .sub, .mul].contains op
  | _ => false

mutual
/-- The names that the expression `e` reads as variables, from left to
right: the roots of its places. -/
def valueRoots : Expr → List Name
  | .funRef _ => []
  | .callValue _ c args => valueRoots c ++ valuesRoots args
  | .call _ args | .list _ args | .listInit _ args => valuesRoots args
  | .method p _ args => placeRoots p ++ valuesRoots args
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => valueRoots a
  | .binary _ a b => valueRoots a ++ valueRoots b
  | .place p | .transfer p | .copy p => placeRoots p
  | .int _ | .num _ | .bool _ | .str _ => []

/-- The names that the expressions `es` read as variables (`valueRoots`). -/
def valuesRoots : List Expr → List Name
  | [] => []
  | e :: es => valueRoots e ++ valuesRoots es

/-- The root of the place `p`, and the names that its indices read. -/
def placeRoots : Place → List Name
  | .var x => [x]
  | .field b _ | .transferred b => placeRoots b
  | .index b i => placeRoots b ++ valueRoots i
  | .deref _ e => valueRoots e
end

/-- Reports the first name that the value `e`, assigned to the name `x`,
reads and that names nothing in scope, when `x` is one of
`valueFirstPreludeNames` that the program does not hide and the assignment
is not an augmented one: such a name, `unknownVariable`, comes before the
name's immutability. A name in scope is a variable, `Self`, a name of the
prelude, or a struct or a function of the program. -/
def typeValueFirst (prog : Program) (x : Name) (e : Expr) : CheckM Unit := do
  if valueFirstPreludeNames.contains x && builtinName prog x && !augmentsSelf x e then
    let s ← get
    let undeclared := fun y => !s.vars.any (·.name == y) && y != "Self" &&
      !preludeNames.contains y && (findStruct prog y).isNone && (findFun prog y).isNone
    if let some y := (valueRoots e).find? undeclared then
      throw (unknownName y)

/-- Rejects the assignment of `e` to `x`, a declaration that no variable in
scope hides: `immutablePlace`, after a name of the value that names
nothing in scope for a name of `valueFirstPreludeNames` (`typeValueFirst`). -/
def rejectDeclaration (prog : Program) (x : Name) (e : Expr) : CheckM Unit := do
  typeValueFirst prog x e
  throw (CheckError.immutablePlace (.var x))

/-- Rejecting a declaration as a target never succeeds. -/
theorem rejectDeclaration_fails (prog : Program) (x : Name) (e : Expr) (s : State)
    (r : Unit × State) : (rejectDeclaration prog x e).run s ≠ .ok r := by
  have failed : ∃ err, (rejectDeclaration prog x e).run s = .error err := by
    unfold rejectDeclaration
    cases h : (typeValueFirst prog x e).run s with
    | error err => exact ⟨err, by rw [StateT.run_bind, h]; rfl⟩
    | ok q => exact ⟨_, by rw [StateT.run_bind, h]; rfl⟩
  obtain ⟨err, h⟩ := failed
  rw [h]
  intro same
  cases same

/-- Rejects the place `p`, assigned to, when it is a subscript of a type
(`rejectLackedMember`), or of a function of the program or another prelude name whose root no variable in scope hides: `notAList` at once for a value
whose type has no subscript (`unsubscriptablePreludeNames`), as the
compiler reports "'T' is not subscriptable" before the indices; otherwise,
after each index expression's own error, `immutablePlace`. A subscript of a
subscript of a function reads the inner one first, which has the error of
any subscript of a function (`lackedError?`). -/
def rejectSubscriptTarget (prog : Program) (p : Place) : CheckM Unit := do
  match p with
  | .index q _ => do
    let function := match q with
      | .var x => (findFun prog x).isSome
      | _ => false
    unless function do rejectLackedMember prog q typeSubscript
    match indexRoot p with
    | some x => do
      if (← findVar x).isNone && (builtinName prog x || (findFun prog x).isSome) then
        if let some t := unsubscriptablePreludeNames.lookup x then
          throw (CheckError.notAList t)
        if q matches .index .. then
          if (findFun prog x).isSome then
            checkIndexExprs prog q
            rejectLackedMember prog (.var x) typeSubscript
        checkIndexExprs prog p
        throw (CheckError.immutablePlace p)
    | none => pure ()
  | _ => pure ()

end MojoGrimoire.Check
