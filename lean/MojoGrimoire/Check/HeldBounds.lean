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
`unprovenConstraint`. So it is for a method that every such type has, but that asks for
more than the bounds give, as `xs.pop()` asks for elements that can be moved (`lacksEvidence`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether one of the traits `ks`, or one of the program that they inherit, is one
of `wanted`, looked for `n` levels deep. -/
def namesOneOf (prog : Program) (wanted : List Name) : Nat → List Name → Bool
  | 0, _ => false
  | n + 1, ks => ks.any fun k => wanted.contains k ||
      (findStruct prog k).any fun sd => sd.trait && namesOneOf prog wanted n sd.conformances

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

/-- Whether `a` is the type of a parameter that a type of the library leaves open, as in
`def f(xs: List)`: the compile-time pass gives it a name of this form. -/
def isOpenedName (a : Name) : Bool := match a.toList with
  | '_' :: '_' :: c :: _ => c.isDigit
  | _ => false

/-- Whether `a` is the type of the keys of the bare `Counter`, or of `Counter[...]`, which leaves the hasher open too:
the compile-time pass gives it a name of this form. Nothing says of such a counter that it can be destroyed, though its
keys can, while `Counter[_]` can be. -/
def isBareKey (a : Name) : Bool := isOpenedName a && (a.splitOn "_V___").length > 1

/-- Whether the struct type `u` lacks what the method `m` of a type that holds
its values needs of them: equality, for a comparison and a search (`searchMethods`), copies, for
every other method and for those of a table, and that they can be destroyed, for one of a table
that may destroy them. Nothing is known of the copies of a type that is left open (`isOpenedName`). -/
def lacksForMethod (prog : Program) (table : Bool) (m : Name) (u : Ty) : Bool :=
  let compares := m == "__eq__" || m == "__ne__" || searchMethods.any (m.startsWith ·)
  match u with
  | .struct s => (findStruct prog s).any fun sd =>
    compares && !["Equatable", "Comparable", "KeyElement"].any sd.conformances.contains ||
      (table || !compares) && (sd.copying == .none || isOpenedName s) ||
      table && (destroyingDictMethods ++ destroyingSetMethods).contains m && lacksBound prog u "Deinitable"
  | _ => false

/-- The trait that the method `m` of the library's type `t`, called with `count` arguments, asks of the
values that `t` holds, where no argument tells their type. -/
def askedTrait? (t : Ty) (m : Name) (count : Nat) : Option Name :=
  match t, m with
  | .list _, "pop" | .list _, "reverse" | .list _, "reserve" | .list _, "swap_elements" => some "Movable"
  | .list _, "clear" | .list _, "shrink" => some "Deinitable"
  | .list _, "copy" | .array .., "copy" => some "Copyable"
  | .struct s, m => match genericOf? s with
    | some "Optional" => if m == "take" then some "Movable" else if m == "copy" then some "Copyable" else none
    | some "Variant" => if m.startsWith "$set" then some "Deinitable" else none
    | some g =>
      if count != 0 || !["Dict", "Set", "Deque", "LinkedList", "Counter"].contains g then none
      else if m == "copy" || g == "Dict" && m == "values" then some "Copyable"
      else if m == "clear" && g != "Counter" then some "Deinitable" else none
    | none => none
  | _, _ => none

/-- Whether nothing proves what the method `m`, called with `count` arguments, asks of the values that the
library's type `t` holds (`askedTrait?`): they have the type of a type parameter whose bounds do not give the
trait, or of an open parameter of the library, of which nothing is known. The keys of `Counter[_]` have what a counter
asks of them. -/
def lacksEvidence (prog : Program) (t : Ty) (m : Name) (count : Nat) : Bool :=
  let counter := genericOf? (match t with | .struct s => s | _ => "") == some "Counter"
  (askedTrait? t m count).any fun k => (heldTypes prog 4 t).any fun
    | .struct a => (findStruct prog a).any (·.archetype) &&
      ((if counter then isBareKey a else isOpenedName a) || lacksBound prog (.struct a) k)
    | _ => false

/-- Whether only type parameters keep the library's type `t` from having the
method `m`. -/
def unprovenMethod (prog : Program) (t : Ty) (m : Name) : Bool :=
  if !(match t with | .struct s => isAppliedName s | .list _ | .array .. => true | _ => false) then false else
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
