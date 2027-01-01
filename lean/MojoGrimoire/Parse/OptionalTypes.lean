import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Dict
import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Check.HeldTypes
import MojoGrimoire.Parse.Niches
import MojoGrimoire.Parse.PlainLines
import MojoGrimoire.Parse.Numbers

/-!
The members of the types of optional values (#1332).

`Optional[T]` is declared as a struct with a hidden list of at most one
element (`MojoGrimoire.Core.heldField`), and its members are functions on
that list. `value()` is a reference to its element, `take()` and
`or_else(d)` move the element out, and a test asks whether there is one.
An `Optional` can be copied, written and compared when a `T` can, and has
`or_else` when a `T` can be destroyed. Where a `T` has a value that stands for none
(`nicheOf?`), the element may be that one, and the optional value is then empty too.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The origin parameters `Self.heldK` that the name of a type of the library's
tokens `toks` holds (`heldSlot`), in the order of their numbers: a pointer to what holds
another names its own origin last. -/
def heldSlotsIn (toks : List Token) : List Name :=
  let count := toks.foldl (init := 0) fun n t => match t.tok with
    | .ident x => if x.startsWith "held" then max n (((x.drop 4).toString.toNat?.map (· + 1)).getD 0) else n
    | _ => n
  (List.range count).map heldSlot

/-- The origin parameters of the struct of the library named `s`, in the order of their
numbers. That of a pointer comes before those of what it points to, which the name writes
first: `Pointer[V[Self.held1], Self.held0]`. -/
def slotsOf (s : Name) : List Name :=
  if (s.splitOn "Self.held").length < 2 then [] else
  let slots := heldSlotsIn ((lex s).toOption.getD [])
  slots.mergeSort fun a b => slotNumber a ≤ slotNumber b
where
  slotNumber (x : Name) : Nat := (x.drop "Self.held".length).toNat?.getD 0

/-- The type of `self` in the struct of tuples or of optional values named `s`:
the struct with its own origin parameters. -/
def holderTy (s : Name) : Ty := .struct (heldName s ((slotsOf s).map broughtOrigin))

/-- What the optional value named `x` holds, as a list. -/
def heldIn (x : Name) : Place := .field (.var x) heldField

/-- The value that the optional value named `x` holds. -/
def heldValue (x : Name) : Place := heldPlace (.var x)

/-- The value of the type `t`, a struct of the library, that its initializer makes
of `es`. The origins that `t` names are given to it, as in `V[o](e)`. -/
def construction (t : Ty) (es : List Expr) : Expr :=
  let made := Expr.call (typeName t) es
  if holdsPointer t then .list t [made] else made

/-- The optional value of the type `t`, which holds values of the type `u`,
that holds the value of each of `es`: one or none. -/
def holding (t u : Ty) (es : List Expr) : Expr := construction t [.list (.list u) es]

/-- Whether the type of optional values named `s` has the members `emptyAfter`: it has no
origin parameters. -/
def emptiesAfter (s : Name) : Bool := (slotsOf s).isEmpty && (heldParts s).2.isEmpty

/-- The name of the member that gives the empty value once its argument, a call of the
type `t` of `None` or `NoneType`, has run. -/
def emptyAfter (t : Ty) : Name := if t == noneTy then "$emptyAfterValue" else "$emptyAfterCall"

/-- The empty optional value of the type `t`, which holds values of the type `u`, that the
inferred `e` of the type `s`, `None` or `NoneType`, converts to: what `e` calls runs first. -/
def emptyFrom (t u : Ty) (e : Expr) (s : Ty) : Expr :=
  let runs := match e with
    | .call f _ => f != noneCall && f != noneTypeName
    | .method .. | .callValue .. => true
    | _ => false
  if runs && emptiesAfter (typeName t) then .call (typeName t ++ "." ++ emptyAfter s) [e] else holding t u []

/-- Whether the optional value named `x` holds a value, and not one whose number, to which the fields `niche` lead,
stands for none. -/
def holds (x : Name) (niche : Option (List Name)) : Expr :=
  let any : Expr := .binary .ne (.call "len" [.place (heldIn x)]) (.int 0)
  niche.elim any fun fs => .binary .and any (isNumbered (heldValue x) fs)

/-- Whether `e` is an inferred dictionary literal with entries (`literalMethod`). -/
def isDictLiteral (e : Expr) : Bool := match e with
  | .call f _ => f.startsWith "Dict[" && f.endsWith ("." ++ literalMethod)
  | _ => false

/-- The elements of `e`, if it is an inferred set literal with some. -/
def bracedElems? (e : Expr) : Option (List Expr) := match e with
  | .call f es => if f.startsWith "SetLiteral[" && f.endsWith ".$of" then some es else none
  | _ => none

/-- What the braces around the elements `es`, inferred as a set of the type `t`,
are where an optional value of the type `exp`, which holds a `u`, is expected:
the arguments of its initializer, which takes one. -/
def braced (exp u : Ty) (es : List Expr) (t : Option Ty) : Expr × Option Ty :=
  match es with
  | [e] =>
    let own := if e matches .int _ then some .int else if t == some (.struct (appliedName "Set" [Print.tyText u])) then some u else none
    let (e, v) := given u (e, own)
    (if v == some u then holding exp u [e] else construction exp [e, .call noneCall []], some exp)
  | _ => (construction exp es, some exp)

/-- The value `r`, inferred with nothing expected, where the type `exp` of
optional values that hold a `u` is expected: the empty one for `None`, one
that holds it for a `u`, or for a function that converts to one, and `none` when it becomes neither. A list literal fits
no initializer of the type, and a dictionary literal none of one that holds
dictionaries. What braces hold are the arguments of the initializer (`braced`), but a set stays
one where it is what the type holds. -/
def wrapped (exp u : Ty) (r : Expr × Option Ty) : Option (Expr × Option Ty) :=
  let t := materialized r.1 r.2
  let plain := mapOrigins fun _ _ => (.inferred, .open)
  if r.1 matches .list .unknown _ | .withDrops (.list .unknown _) _ _ _ || (isDictLiteral r.1 && isDictTy u) then
    some (construction exp [r.1, .call noneCall []], some exp)
  else if let some es := (bracedElems? r.1).filter fun _ => t != some u then some (braced exp u es t)
  else if t == some exp then some (r.1, t)
  else if t == some .noneType || t == some noneTy then some (emptyFrom exp u r.1 (t.getD .noneType), some exp)
  else if t == some u || t.any fun t => fnConverts t u || r.1 matches .funRef _ && nameConverts t u then
    some (holding exp u [r.1], some exp)
  -- Where the callee has an origin parameter, the value says what it is.
  else if (originParts u).any (isOpenRoot ·.root) && t.any fun t => holdsPointer t && plain t == plain u then
    let exp := optionalOf (t.getD u)
    some (holding exp (t.getD u) [r.1], some exp)
  else if isHeldView u && t.any isView then some (holding exp u [(given u r).1], some exp)
  else none

/-- The members that every `Optional[T]` has, whose type is named `s`. The error
of `o[]` on an empty `o` is an `EmptyOptionalError[t]`. With a `niche` (`holds`) the hidden list may have an element
where `o` is empty, so `value` and `take` look first, and then ask for a second element, which it never has. -/
def optionalMembers (s : Name) (t : Ty) (niche : Option (List Name)) : List FunDecl :=
  let self (c : Conv) : Param := ⟨c, "self", holderTy s⟩
  let holds (x : Name) := holds x niche
  let looks (second : Expr) (body : List Stmt) : List Stmt :=
    if niche.isNone then body else [.ifElse (holds "self") body [], .ret (some second)]
  let reads (m : Name) := (⟨m, [self .ref], t, [.ret (some (.place (heldValue "self")))], some ["self"], false⟩ : FunDecl)
  let takes (m : Name) := (⟨m, [self .mutable], t, [.ret (some (.method (heldIn "self") "pop" []))], none, false⟩ : FunDecl)
  -- The memory of an empty one holds the number, which a use of its address finds there (`Interp.fillEmpty`).
  let bare (fd : FunDecl) : FunDecl := if niche.isNone then fd else
    let first := Place.deref "$refPointer" (.method (heldIn "self") "unsafe_ptr" [])
    { fd with body := .expr (.place (.deref "$refOffset" (.method first offsetPlace [.int 0]))) :: fd.body }
  let value := { reads "value" with body := looks (.place (.index (heldIn "self") (.int 1))) (reads "value").body }
  let take := { takes "take" with body := looks (.method (heldIn "self") "pop" [.int 1]) (takes "take").body }
  let ends : Stmt := .ifElse (holds "self") [.expr (.call "deinit_func" [.method (heldIn "self") "$take" [.int 0]])] []
  let error := appliedName "EmptyOptionalError" [Print.tyText t]
  let empty (given : Ty) : FunDecl :=
    ⟨emptyAfter given, [⟨.read, "value", given⟩], holderTy s, [.ret (some (holding (holderTy s) t []))], none, false⟩
  let listed : FunDecl := ⟨heldList, [self .read], .list t,
    looks (.list (.list t) []) [.ret (some (.list (.list t) [.place (heldValue "self")]))], none, false⟩
  (if emptiesAfter s then [empty .noneType, empty noneTy] else []) ++ (if niche.isSome then [listed] else []) ++ [value, bare (reads "unsafe_value"), take, bare (takes "unsafe_take"),
    { reads "__getitem__" with
      raises := .error (.struct error)
      body := [.ifElse (holds "self") [] [.expr (.call "$raise" [.call error []])],
        .ret (some (.place (heldValue "self")))] },
    ⟨"__bool__", [self .read], .bool, [.ret (some (holds "self"))], none, false⟩,
    ⟨"__invert__", [self .read], .bool, [.ret (some (.unary .not (holds "self")))], none, false⟩,
    ⟨"or_else", [self .owned, ⟨.owned, "default_value", t⟩], t,
      -- The value moves once, out of the optional value.
      [.ifElse (holds "self") [.decl "$value" t (some (.method (heldIn "self") "$take" [.int 0])), .ret (some (.transfer (.var "$value")))] [],
        .ret (some (.transfer (.var "default_value")))], none, false⟩,
    ⟨"deinit_with", [self .deinit, ⟨.read, "deinit_func", .fn (.cons none .owned t .nil) .noneType false⟩], .noneType, [ends], none, false⟩]

/-- The comparisons of the optional values whose type is named `s`: two
empty ones are equal, an empty one and a full one are not, and two full ones
are when what they hold is. -/
def optionalEquality (s : Name) (niche : Option (List Name)) : List FunDecl :=
  let holds (x : Name) := holds x niche
  let compare (m : Name) (op : BinOp) (same : Bool) : FunDecl :=
    ⟨m, [⟨.read, "self", holderTy s⟩, ⟨.read, "other", holderTy s⟩], .bool,
      [.ifElse (holds "self")
        [.ifElse (holds "other")
          [.ret (some (.binary op (.place (heldValue "self")) (.place (heldValue "other"))))] [],
          .ret (some (.bool (!same)))] [],
        .ret (some (if same then .unary .not (holds "other") else holds "other"))], none, false⟩
  [compare "__eq__" .eq true, compare "__ne__" .ne false]

/-- The method that writes an optional value whose type is named `s`: what
it holds, or `None`. -/
def optionalWriter (s : Name) (niche : Option (List Name)) : FunDecl :=
  ⟨"write_to", [⟨.read, "self", holderTy s⟩, ⟨.mutable, "writer", .struct writerName⟩], .noneType,
    [.ifElse (holds "self" niche) (writeParts [.place (heldValue "self")]) (writeParts [.str "None"])], none, false⟩

/-- The struct of the optional values of the type `t`, named `s`. -/
def optionalDecl (prog : Program) (s : Name) (t : Ty) : StructDecl :=
  let writes := t != .noneType && heldPrintable prog t
  let equal := t != .noneType && heldEquatable prog t
  let niche := nicheOf? prog.structs (.mk fun _ => structLayouts prog.structs prog.decorators) 64 t
  { name := s, fields := [(heldField, .list t)], copying := copyingOf prog t, fieldwiseInit := true
    statics := if emptiesAfter s then [emptyAfter .noneType, emptyAfter noneTy] else []
    init := none, deinit := none
    -- No function can take a function with a `ref` parameter, so `deinit_with` has no argument then (#934).
    methods := (optionalMembers s t niche).filter (fun fd => (fd.name != heldList || copyingOf prog t == .implicit) && (fd.name != "or_else" || !lacksBound prog t "Deinitable") &&
      (fd.name != "deinit_with" || !(t matches .fn ..) || Check.validTy prog t)) ++ (if equal then optionalEquality s niche else []) ++
      (if writes then [optionalWriter s niche] else [])
    conformances := ownTraits prog [t] ++ ["Boolable", "Defaultable", "Iterable", "IterableOwned"] ++
      (if equal then ["Equatable"] else []) ++ ["Writable", "RegisterPassable"].filter (fun k => (k != "Writable" || t != .noneType) && conformsTo prog t k && !prog.holdsGiven t k) }

end MojoGrimoire.Parse
