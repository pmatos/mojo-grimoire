import MojoGrimoire.Check.Errors
import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Core.Dict

/-!
The error of a method that a type of the library has only for some of the
types that it holds (#1332, #1770, #2059).

`v.copy()` needs values that can be copied, and `a == b` values that can be
compared. A type that lacks this breaks the constraint. The bounds of a type
parameter do not say that it is lacking, only that nothing proves it, so when
type parameters alone are in the way the error is another one:
`unprovenConstraint`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The types of the values that a value of the library's type `t` holds, those
of other library types that it holds in place of these. -/
def heldTypes (prog : Program) : Nat → Ty → List Ty
  | n + 1, .struct s =>
    if !isAppliedName s then [.struct s] else
      (findStruct prog s).elim [] fun sd => sd.fields.flatMap fun (_, u) => heldTypes prog n u
  | n + 1, .list u | n + 1, .array u _ => heldTypes prog n u
  | _, t => [t]

/-- Whether the program declares each of the library's types that a value of the type `t` holds, and `t`. -/
def declaredParts (prog : Program) : Nat → Ty → Bool
  | n + 1, .struct s =>
    !isAppliedName s || (findStruct prog s).any fun sd => sd.fields.all fun (_, u) => declaredParts prog n u
  | n + 1, .list u | n + 1, .array u _ => declaredParts prog n u
  | _, _ => true

/-- Whether the struct type `u` lacks what the method `m` of a type that holds
its values needs of them: equality, for a comparison, copies, for every
method but the comparison of a type that is no table, and that they can be
destroyed, for one that may destroy them. -/
def lacksForMethod (prog : Program) (table : Bool) (m : Name) (u : Ty) : Bool :=
  let compares := m == "__eq__" || m == "__ne__"
  match u with
  | .struct s => (findStruct prog s).any fun sd =>
    compares && !["Equatable", "Comparable", "KeyElement"].any sd.conformances.contains ||
      (table || !compares) && sd.copying == .none ||
      table && destroyingDictMethods.contains m && lacksBound prog u "Deinitable"
  | _ => false

/-- Whether only type parameters keep the library's type `t` from having the
method `m`. -/
def unprovenMethod (prog : Program) (t : Ty) (m : Name) : Bool :=
  if !(match t with | .struct s => isAppliedName s | _ => false) then false else
  let lacking := (heldTypes prog 4 t).filter (lacksForMethod prog (constrainedLookup t m) m)
  !lacking.isEmpty && lacking.all fun
    | .struct s => (findStruct prog s).any (·.archetype)
    | _ => false

/-- Whether `t` is a place for a value (`maybeOwner`) of a type parameter. Generic code knows too
little of the parameter to say whether the place has a method that needs more of it (#1822). -/
def placeOfParameter (prog : Program) (t : Ty) : Bool :=
  match t with
  | .struct s => s.startsWith (maybeOwner ++ "[") && (dataStruct prog s).any fun sd => sd.fields.any fun
    | (_, .listIter (.struct u) _) => (dataStruct prog u).any (·.archetype)
    | _ => false
  | _ => false

/-- The error of the method `m` that the type `t` lacks for what it holds. -/
def constraintError (prog : Program) (t : Ty) (m : Name) : CheckError :=
  if unprovenMethod prog t m || placeOfParameter prog t then .unprovenConstraint m else .violatedConstraint t m

/-- The error of the operator that calls the method `m`, by the callee `f`, when no
declaration takes its operands: a comparison of two values that hold type parameters may only lack
the proof that these can be compared. -/
def operatorError (prog : Program) (f m : Name) : CheckError :=
  let unproven := (calleeMethod f).any fun (s, _) => isOptionalName s && unprovenMethod prog (.struct s) m
  if unproven then .unprovenConstraint m else .noMatchingMethod m

end MojoGrimoire.Check
