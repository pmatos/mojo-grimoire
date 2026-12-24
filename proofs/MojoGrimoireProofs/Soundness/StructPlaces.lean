import MojoGrimoireProofs.Soundness.ListUseGrammar
import MojoGrimoireProofs.Check.EnvCases

/-!
Which struct places the shared proof can use. The same field paths
describe reads from parameters and from the receiver being initialized.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A `read` parameter of a struct type of the program that is not used by
value and whose name names no origins. -/
def structParam (prog : Program) (prm : Param) : Bool :=
  prm.conv == .read && match prm.ty with
    | .struct s => !s.endsWith "}" && (findStruct prog s).any (!·.registerPassable)
    | _ => false

/-- The `read` struct parameters of the function `fd`, each with its type. -/
def structParams (prog : Program) (fd : FunDecl) : List (Name × Ty) :=
  (fd.params.filter (structParam prog)).map fun prm => (prm.name, prm.ty)

/-- The variable that a place of fields starts from. -/
def placeRoot : Place → Option Name
  | .var x => some x
  | .field q _ => placeRoot q
  | _ => none

/-- Whether `s` is the name of a struct with members of its own beside its
fields, a type of optional values or the type of a range, the type of the
value that the name of a type is, or a type that names origins. -/
def ownMembers (s : Name) : Bool :=
  isOptionalName s || s == codepointName || (rangeType? (.struct s)).isSome || (typeValue? s).isSome ||
    s.endsWith "}"

/-- A struct with no members but its own is no type of the value that a type's name is. -/
theorem typeValue_of_own {s : Name} (own : ownMembers s = false) : typeValue? s = none := by
  simp only [ownMembers, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at own
  exact own.1.2

/-- A struct with no members but its own names no origins. -/
theorem ends_of_own {s : Name} (own : ownMembers s = false) : s.endsWith "}" = false :=
  (Bool.or_eq_false_iff.mp own).2

/-- The type of the place of fields `p` whose variable has the type `t`:
each field is one that the struct of the type before it declares. An
element of a tuple is no such field, nor is one that holds a pointer. -/
def pathTy (prog : Program) (t : Ty) : Place → Option Ty
  | .var _ => some t
  | .field q f => match pathTy prog t q with
    | some (.struct s) =>
      if ownMembers s || isElementField f then none
      else (prog.structs.find? (·.name == s)).bind (declaredTy · f)
    | _ => none
  | _ => none

/-- Whether the place `p` reads an `Int` or a `Bool` field of one of the
struct parameters `P`, through any number of fields. -/
def fieldRead (prog : Program) (P : List (Name × Ty)) : Place → Bool
  | p@(.field ..) => match placeRoot p with
    | some x => match P.lookup x with
      | some t => (pathTy prog t p).any fun u => u == .int || u == .bool
      | none => false
    | none => false
  | _ => false

/-- A struct parameter or one of its struct fields, for forwarding. -/
def forwardPlace (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .place p => (placeRoot p).any fun x => (P.lookup x).any fun t =>
      (pathTy prog t p).any fun u => (u matches .struct _)
  | _ => false

/-- A struct parameter has a struct type that names no origins. -/
theorem structParam_own {prog : Program} {prm : Param} (h : structParam prog prm = true) :
    ∃ S, prm.ty = .struct S ∧ S.endsWith "}" = false := by
  simp only [structParam, Bool.and_eq_true] at h
  have ty := h.2
  split at ty
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at ty
    exact ⟨_, ‹_›, ty.1⟩
  · cases ty

/-- A struct parameter has a struct type. -/
theorem structParam_ty {prog : Program} {prm : Param} (h : structParam prog prm = true) : ∃ S, prm.ty = .struct S :=
  let ⟨S, ty, _⟩ := structParam_own h
  ⟨S, ty⟩

/-- A scalar parameter is no struct parameter. -/
theorem structParam_scalar {prog : Program} {prm : Param} (h : scalarParam prm = true) :
    structParam prog prm = false := by
  obtain ⟨-, ty⟩ := scalarParam_parts h
  rcases ty with t | t <;> simp [structParam, t]

/-- A function with scalar parameters has no struct parameters. -/
theorem structParams_scalar {prog : Program} {fd : FunDecl} (h : ∀ prm ∈ fd.params, scalarParam prm = true) :
    structParams prog fd = [] := by
  simp only [structParams, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro prm mem
  simp [structParam_scalar (h prm mem)]

end MojoGrimoire.Soundness
