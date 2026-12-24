import MojoGrimoire.Core.Optional
import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.StructResolution

/-!
The members of the types of optional values (#1332).

`Optional[T]` is declared as a struct with a hidden list of at most one
element (`MojoGrimoire.Core.heldField`), and its members are functions on
that list. `value()` is a reference to its element, `take()` and
`or_else(d)` move the element out, and a test asks whether there is one.
An `Optional` can be copied, written and compared when a `T` can, and has
`or_else` when a `T` can be destroyed.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the optional value named `x` holds, as a list. -/
def heldIn (x : Name) : Place := .field (.var x) heldField

/-- The value that the optional value named `x` holds. -/
def heldValue (x : Name) : Place := heldPlace (.var x)

/-- The optional value of the type `t`, which holds values of the type `u`,
that holds the value of each of `es`: one or none. -/
def holding (t u : Ty) (es : List Expr) : Expr := .call (typeName t) [.list (.list u) es]

/-- Whether the optional value named `x` holds a value. -/
def holds (x : Name) : Expr := .binary .ne (.call "len" [.place (heldIn x)]) (.int 0)

/-- The value `r`, inferred with nothing expected, where the type `exp` of
optional values that hold a `u` is expected: the empty one for `None`, one
that holds it for a `u`, and `none` when it becomes neither. A list literal
fits no initializer of the type. -/
def wrapped (exp u : Ty) (r : Expr × Option Ty) : Option (Expr × Option Ty) :=
  let t := materialized r.1 r.2
  if r.1 matches .list .unknown _ | .withDrops (.list .unknown _) _ _ _ then
    some (.call (typeName exp) [r.1, .call noneCall []], some exp)
  else if t == some exp then some (r.1, t)
  else if t == some .noneType then some (holding exp u [], some exp)
  else if t == some u then some (holding exp u [r.1], some exp)
  else none

/-- The text of the type `t` in the error of `o[]` on an empty `o`. -/
def errorTyText : Ty → String
  | .int => "SIMD[DType.int, 1]"
  | t => Print.tyText t

/-- The members that every `Optional[T]` has, whose type is named `s`. -/
def optionalMembers (s : Name) (t : Ty) : List FunDecl :=
  let self (c : Conv) : Param := ⟨c, "self", .struct s⟩
  let reads (m : Name) := (⟨m, [self .ref], t, [.ret (some (.place (heldValue "self")))], some ["self"], false⟩ : FunDecl)
  let takes (m : Name) := (⟨m, [self .mutable], t, [.ret (some (.method (heldIn "self") "pop" []))], none, false⟩ : FunDecl)
  let error := "EmptyOptionalError[" ++ errorTyText t ++ "]()"
  [reads "value", reads "unsafe_value", takes "take", takes "unsafe_take",
    { reads "__getitem__" with
      effect := .mayRaise
      body := [.ifElse (holds "self") [] [.expr (.call "$raise" [.call "Error" [.str error]])],
        .ret (some (.place (heldValue "self")))] },
    ⟨"__bool__", [self .read], .bool, [.ret (some (holds "self"))], none, false⟩,
    ⟨"__invert__", [self .read], .bool, [.ret (some (.unary .not (holds "self")))], none, false⟩,
    ⟨"or_else", [self .owned, ⟨.owned, "default_value", t⟩], t,
      [.ifElse (holds "self") [.ret (some (.method (heldIn "self") "pop" []))] [],
        .ret (some (.transfer (.var "default_value")))], none, false⟩,
    ⟨"deinit_with", [self .deinit, ⟨.read, "deinit_func", .fn (.cons none .owned t .nil) .noneType false⟩], .noneType,
      [.expr (.method (.transferred (heldIn "self")) "deinit_with" [.place (.var "deinit_func")])], none, false⟩]

/-- The comparisons of the optional values whose type is named `s`: two
empty ones are equal, an empty one and a full one are not, and two full ones
are when what they hold is. -/
def optionalEquality (s : Name) : List FunDecl :=
  let compare (m : Name) (op : BinOp) (same : Bool) : FunDecl :=
    ⟨m, [⟨.read, "self", .struct s⟩, ⟨.read, "other", .struct s⟩], .bool,
      [.ifElse (holds "self")
        [.ifElse (holds "other")
          [.ret (some (.binary op (.place (heldValue "self")) (.place (heldValue "other"))))] [],
          .ret (some (.bool (!same)))] [],
        .ret (some (if same then .unary .not (holds "other") else holds "other"))], none, false⟩
  [compare "__eq__" .eq true, compare "__ne__" .ne false]

/-- The method that writes an optional value whose type is named `s`: what
it holds, or `None`. -/
def optionalWriter (s : Name) : FunDecl :=
  let write (e : Expr) := Stmt.expr (.method (.var "w") "write" [e])
  ⟨"write_to", [⟨.read, "self", .struct s⟩, ⟨.mutable, "w", .string⟩], .noneType,
    [.ifElse (holds "self") [write (.place (heldValue "self"))] [write (.str "None")]], none, false⟩

/-- The struct of the optional values of the type `t`, named `s`. -/
def optionalDecl (prog : Program) (s : Name) (t : Ty) : StructDecl :=
  let writes := t != .noneType && printable prog t
  let equal := t != .noneType && equatable prog t
  { name := s, fields := [(heldField, .list t)], copying := copyingOf prog t, fieldwiseInit := true
    init := none, deinit := none
    methods := (optionalMembers s t).filter (fun fd => fd.name != "or_else" || !lacksBound prog t "Deinitable") ++ (if equal then optionalEquality s else []) ++
      (if writes then [optionalWriter s] else [])
    conformances := ownTraits prog [t] ++ ["Boolable", "Defaultable"] ++
      (if equal then ["Equatable"] else []) ++ (if writes then ["Writable"] else []) }

end MojoGrimoire.Parse
