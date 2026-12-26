import MojoGrimoire.Check.MethodSignature
import MojoGrimoire.Check.PointerTypes
import MojoGrimoire.Check.TextIters
import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.SpreadLanes

/-!
The methods of a pointer (#1822), Mojo's `Pointer`: a small value that names
the place of one value, its target. `p[]` is that place, and `p[i]`, the
place `i` values further. A pointer moved by `unsafe_offset`, or by `+`, has the
origin of the one it was made of. The operator `-` takes two pointers. Pointers to values of one type
compare by their places, whatever their origins.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The method that makes a pointer to the value of a place, Mojo's
`Pointer(to=p)`. No program can write its name. -/
def pointerMaker : Name := "$pointer"

/-- The method of the place `p[i]` of a pointer. -/
def offsetPlace : Name := "$offset"

/-- The method that gives the address of a pointer's target, Mojo's `Int(p)`
(#1903). -/
def pointerAddress : Name := "$address"

/-- The method of a pointer that gives its text, the address as `hex` writes it. -/
def pointerText : Name := "$hex"

/-- The call that makes a pointer of an address, Mojo's
`Pointer[T, o](unsafe_from_address=n)` (#1903). -/
def fromAddress : Name := "$fromAddress"

/-- The signature of `fromAddress`: the pointer may change what is there,
whatever its type, and no variable is known to hold it. The type written before
the call says more (`pointerGiven`). -/
def fromAddressSig : Signature :=
  ⟨none, [⟨.read, "unsafe_from_address", .int⟩], .listIter .unknown (.pointer .changing .untracked), none, false⟩

/-- The function of a pointer type that gives a pointer to nothing, which only
compares and has a number (#1903). -/
def danglingName : Name := "unsafe_dangling"

/-- The pointer to nothing of the type `t`. -/
def danglingPointer (t : Ty) : Expr := .list t [.call fromAddress [.int 8]]

/-- The type of a pointer to what is passed for the parameter `x`, a value of
type `t`: it may change the value when that can change. -/
def pointerTo (t : Ty) (x : Name) (steps : List OriginStep := []) : Ty :=
  .listIter t (.pointer (.same [x]) (.parts [⟨x, steps⟩]))

/-- A parameter `x` that takes a pointer to a value of type `t`, of any
origin, and only its place. -/
def anyPointer (t : Ty) (x : Name) : Param :=
  ⟨.read, x, .listIter t (.pointer .reading (.parts [⟨openRoot x, []⟩]))⟩

/-- The receiver of a method whose result is a pointer to it. No program can
write this name, so no origin in the type of the receiver is it. -/
def pointedSelf : Name := "$self"

/-- The method `pointerMaker` of a value of type `t`. With an argument, the pointer only reads: a
function that borrows its argument makes one (#1825). -/
def pointerMakerSig (t : Ty) (reads := false) : Signature :=
  if reads then ⟨some ⟨.ref, pointedSelf, t⟩, [⟨.read, "reads", .bool⟩],
    .listIter t (.pointer .reading (.parts [⟨pointedSelf, []⟩])), none, false⟩
  else ⟨some ⟨.ref, pointedSelf, t⟩, [], pointerTo t pointedSelf, none, false⟩

/-- The method of a pointer that gives a view of the values from its target on,
Mojo's `Span(unsafe_ptr=p, length=n)` (#1903). -/
def spanMethod : Name := "$span"

/-- The methods that give the bytes that a value of the target's type takes,
and those that its address is a multiple of, Mojo's `size_of[T]()` and
`align_of[T]()` (#1903). -/
def layoutMethods : List (Name × Name) := [("size_of", "$size"), ("align_of", "$align")]

/-- The type of a pointer to a byte of a text, of the origin `o`. -/
def bytePointer (kind : PointerKind) (o : PointerOrigin) : Ty :=
  .listIter (.num (.int .uint8)) (.pointer kind o)

/-- The method of a pointer that gives new memory for values of its type, Mojo's
`unsafe_alloc[T](n)`: how many, and what its address is a multiple of. -/
def newMethod : Name := "$new"

/-- That of the memory of the function that runs, Mojo's
`unsafe_stack_allocation[n, T]()`. -/
def stackMethod : Name := "$stack"

/-- What stands for a function that is no method of a pointer and takes a named
argument in brackets, `unsafe_memset_zero[count=n](p)`. -/
def bracketMark : Name := "$brackets"

/-- The methods that a call of an imported function with arguments in brackets
stands for. -/
def typedMethods : List (Name × Name) :=
  layoutMethods ++ (Core.bareAllocation, newMethod) :: Core.stackFunctions.map (·, stackMethod) ++
    ("unsafe_memset_zero" :: Core.fillingFunctions).map (·, bracketMark)

/-- The methods of a pointer that stand for others, or for functions of the
library. -/
def helperMethods : List Name :=
  ["write", "$writeCopy", "$writeMade", "unsafe_write_move_from", "swap_pointees", "unsafe_deinit_pointee_with"]

/-- The methods of a list that give a pointer to its storage, beside `unsafe_ptr`, and the steps from the
list to the origin of that pointer (#1219). `_storage_ptr` points to the first element, with the origin of the
list itself, so a change of the list does not end it. `_unsafe_next_uninit_ptr` points behind the last
element, with the origin of the elements. -/
def storagePointers : List (Name × List OriginStep) :=
  [("_storage_ptr", []), ("_unsafe_next_uninit_ptr", [.element])]

/-- The signature of `unsafe_ptr` of a list, an array or a view of type `t`,
which gives a pointer to its first element (#1903), and of the other methods `m` of a list that give one
(`storagePointers`). That of a view of a text
points to the first byte that it shows, which it may only read (#2086), and that
of a `StaticString` to a byte that never dies (#1820). Such a method named without a call is
`unsupportedBoundMethod` (`boundMethod?`, #1219). -/
def elementsPointer (t : Ty) (m : Name := "unsafe_ptr") : Option Signature :=
  let sig (u : Ty) (steps : List OriginStep) : Option Signature :=
    some ⟨some ⟨.ref, pointedSelf, t⟩, [], pointerTo u pointedSelf steps, none, false⟩
  if m != "unsafe_ptr" then
    match t with
    | .list u => (storagePointers.lookup m).bind (sig u)
    | _ => none
  else match t with
  | .listIter (.struct "$text") (.view _) =>
    some ⟨some ⟨.ref, pointedSelf, t⟩, [], bytePointer .reading (.parts [⟨pointedSelf, []⟩]), none, false⟩
  | .struct "StaticString[]" => some ⟨some ⟨.read, pointedSelf, t⟩, [], bytePointer .reading .static, none, false⟩
  | .list u => sig u [.element]
  | .array u _ | .listIter u (.view _) => sig u []
  | _ => none

/-- The signature of the method `m` of a text that gives a pointer to its first
byte (#1903), or a text for C, which a change of the text ends (#1907). -/
def textPointer (m : Name) : Option Signature :=
  let sig (conv : Conv) (t : Ty) (kind : PointerKind) (steps : List OriginStep := []) : Option Signature :=
    some ⟨some ⟨conv, pointedSelf, .string⟩, [],
      .listIter t (.pointer kind (.parts [⟨pointedSelf, steps⟩])), none, false⟩
  match m with
  | "unsafe_ptr" => sig .read (.num (.int .uint8)) .reading [.element]
  | "unsafe_ptr_mut" => sig .mutable (.num (.int .uint8)) .changing [.element]
  | "as_c_string_span" => sig .mutable foreignText .reading [.element]
  | _ => none

/-- The method of a text for C that gives a view of its bytes without the zero one, Mojo's
`as_bytes` (#2086). -/
def bytesMethod : Name := "$textBytes"

/-- The method of a text for C that gives a view of it as `print` writes it
(#2086). -/
def shownMethod : Name := "$shown"

/-- The method of a pointer that gives the text for C that starts at its target,
Mojo's `CStringSpan(unsafe_from_ptr=p)` (#2086). -/
def textAtMethod : Name := "$cText"

/-- The same for any pointer to bytes, for Mojo's
`String(unsafe_from_utf8_ptr=p)` (#2086). -/
def bytesAtMethod : Name := "$bytesAt"

/-- The methods of a pointer that give one to the same address with another
type of target, another origin, or the right to change it (#1903). -/
def castMethods : List Name := ["unsafe_bitcast", "unsafe_origin_cast", "unsafe_mut_cast"]

/-- The type that the method `m` in `castMethods` gives, of a pointer to a value of
type `t` with `k` and `o`, as far as the method alone tells: what is in its
brackets says the rest. -/
def castResult (m : Name) (t : Ty) (k : PointerKind) (o : PointerOrigin) : Ty :=
  match m with
  | "unsafe_bitcast" => .listIter .unknown (.pointer k o)
  | "unsafe_origin_cast" => .listIter t (.pointer k .untracked)
  | _ => .listIter t (.pointer .changing o)

/-- Whether the method `m` of a pointer changes what is in memory at its
target, and needs no value there before or leaves none (#1903). -/
def changesTarget (m : Name) : Bool :=
  ["unsafe_write", "$write", "unsafe_store", "unsafe_take_pointee", "$take", "unsafe_deinit_pointee",
      "unsafe_free", "$copy", "$fill"].contains
    ((laneMove? m).elim m (·.1)) || (spreadMove? m).any (·.writes)

/-- The method that makes a view of what the view `s` shows one whose type names
its origin, as a field `Span[T, Self.o]` takes it. No program can write its
name, nor that of `heldShown`. -/
def viewHeld : Name := "$hold"

/-- The method of a view whose type names its origin that reads it as a view. -/
def heldShown : Name := "$seen"

/-- Whether the method `m` gives a place that a pointer names, or a view that
starts there. -/
def pointeeMethod (m : Name) : Bool := m == "__getitem__" || m == offsetPlace || m == spanMethod || m == bytesMethod || m == heldShown

/-- Whether the method `m` of a pointer reads the pointer alone. Any other is a call that is given the
pointer, and may reach what it points to. -/
def pointerOnly (m : Name) : Bool :=
  pointeeMethod m || ["unsafe_offset", "unsafe_bitcast", "unsafe_origin_cast", "$size", "$align", "$held",
    "__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__"].contains m

/-- Whether the method `m` of a pointer gives another pointer in place of it, with the same origin. -/
def movesPointer (m : Name) : Bool := m == "unsafe_offset" || m == "unsafe_bitcast" || m == "unsafe_origin_cast"

/-- The method `viewHeld` where a list, which is no view yet, becomes one: that is an
initializer, with an error of its own (#1225). -/
def viewMade : Name := "$made"

/-- Whether the method `m` makes a view whose type names its origin. -/
def makesHeld (m : Name) : Bool := m == viewHeld || m == viewMade

/-- The method `viewHeld` of a view of elements of type `t`. -/
def viewHeldSig (t : Ty) : Signature :=
  ⟨some ⟨.ref, "self", heldViewTy t⟩, [],
    .listIter t (.held (.same ["self"]) (.parts [⟨"self", []⟩])), none, false⟩

/-- The method `viewHeld` of the list of views of a text that a method such as `split`
gives: the type of its elements names what they show (#1820). -/
def viewsHeldSig : Signature :=
  ⟨some ⟨.ref, "self", .list textSpan⟩, [], .list (.listIter (.struct "$text") (.held .reading (.parts [⟨"self", []⟩]))), none, false⟩

/-- The method `heldShown` of the list `t` of views whose types name their origins: the same list as one of
views that do not (#1820). -/
def viewsShownSig (t : Ty) : Signature := ⟨some ⟨.read, "self", t⟩, [], .list textSpan, none, false⟩

/-- The signature of `viewHeld` or `heldShown` on a value of the type `t`, if that is a list of views of a text. -/
def viewsSig? (t : Ty) (m : Name) : Option Signature :=
  if m == viewHeld then if t == .list textSpan then some viewsHeldSig else none
  else if m == heldShown && (t matches .list (.listIter (.struct "$text") (.held ..))) then some (viewsShownSig t) else none

/-- The error of the method `m` of `spreadMoves` on a pointer of the kind `k` to a value of the type `t`, which has to be
a number but no `Bool`, and one that may change where the method writes (#1822). -/
def spreadError? (t : Ty) (k : ListTraversal) (m : Name) : Option CheckError := do
  let s ← spreadMove? m
  guard (t != .num s.moved.lane || s.moved.lane == .bool || s.writes && k matches .pointer .reading _)
  pure (.typeMismatch (.listIter (.num s.moved.lane) (.pointer .changing .open)) (.listIter t k))

/-- The kind `k` of a pointer, for one that only reads its target. -/
def readingOnly : ListTraversal → ListTraversal
  | .pointer _ o => .pointer .reading o
  | k => k

/-- The type of the elements where the method `m` of a value of type `t` makes a view whose
type names its origin. -/
def heldFrom? (t : Ty) (m : Name) : Option Ty :=
  match t with
  | .listIter u (.view _) => if makesHeld m then some u else none
  | _ => none

/-- The signature of the method `m` of a pointer to a value of type `t`,
called with `n` arguments, when `k` is a pointer's: none for a method that it
lacks. The place `p[]` is a part of no parameter: its origin is the
pointer's own (`pointeeMethod`). A pointer to a number has methods that read
and write a vector (`laneMove?`, `spreadMove?`), but for vectors of `Bool`, which lie in memory
in another way. -/
def pointerMethod (t : Ty) (k : ListTraversal) (m : Name) (n : Nat) : Option Signature :=
  let self := Ty.listIter t k
  let read : Param := ⟨.read, "self", self⟩
  if t == foreignText then
    match m with
    | "ptr" => some ⟨some read, [], .listIter foreignChar (readingOnly k), none, false⟩
    | "$textBytes" => some ⟨some read, [], .listIter (.num (.int .uint8)) (.view .reading), some ["self"], false⟩
    | "copy" => some ⟨some read, [], self, none, false⟩
    | "$shown" => some ⟨some read, [], .listIter (.struct "$text") (.view .reading), some ["self"], false⟩
    | _ => none
  else if m == textAtMethod || m == bytesAtMethod then some ⟨some read, [], .listIter foreignText k, none, false⟩
  else
  if let (.pointer .., some (fn, v)) := (k, laneMove? m) then
    if t != .num v.lane || v.lane == .bool then none
    else if fn == "unsafe_load" then some ⟨some read, [], v.ty, none, false⟩
    else some ⟨some read, [⟨.read, "value", v.ty⟩], .noneType, none, false⟩
  else
  if let (.pointer .., some s) := (k, spreadMove? m) then
    some ⟨some read, s.given.map fun x => ⟨.read, x, s.paramTy x⟩, if s.writes then .noneType else s.moved.ty, none, false⟩
  else
  match k, m with
  | .pointer .., "__getitem__" => if n == 0 then some ⟨some read, [], t, some ["self"], false⟩ else none
  | .pointer .., "$offset" => some ⟨some read, [⟨.read, "offset", .int⟩], t, some ["self"], false⟩
  | .pointer .., "unsafe_offset" | .pointer .., "__add__" =>
    some ⟨some read, [⟨.read, "offset", .int⟩], self, none, false⟩
  | .pointer .., "__sub__" | .pointer .., "offset_from" => some ⟨some read, [anyPointer t "other"], .int, none, false⟩
  | .pointer _ o, "as_imm" => some ⟨some read, [], .listIter t (.pointer .reading o), none, false⟩
  | .pointer k _, "$span" =>
    let access : ViewAccess := match k with
      | .changing => .changing
      | .reading => .reading
      | _ => .inferred
    some ⟨some read, [⟨.read, "length", .int⟩], .listIter t (.view access), some ["self"], false⟩
  | .pointer .., "$size" | .pointer .., "$align" => some ⟨some read, [], .int, none, false⟩
  | .pointer .., "$new" | .pointer .., "$stack" =>
    let alignment := if n == 2 then [⟨.read, "alignment", .int⟩] else []
    some ⟨some read, ⟨.read, "count", .int⟩ :: alignment, .listIter t (.pointer .changing .untracked), none, false⟩
  | .pointer .., "$copy" => some ⟨some read, [anyPointer t "src", ⟨.read, "count", .int⟩], .noneType, none, false⟩
  | .pointer .., "$fill" =>
    some ⟨some read, [⟨.read, "value", .num (.int .uint8)⟩, ⟨.read, "count", .int⟩], .noneType, none, false⟩
  | .pointer .., "$compare" => some ⟨some read, [anyPointer t "other", ⟨.read, "count", .int⟩], .int, none, false⟩
  | .pointer .., "$held" => some ⟨some ⟨.ref, pointedSelf, self⟩, [], pointerTo t pointedSelf, none, false⟩
  | .pointer .., "$free" | .pointer .., "unsafe_free" => some ⟨some read, [], .noneType, none, false⟩
  | .pointer .., "$address" => some ⟨some read, [], .int, none, false⟩
  | .pointer .., "$hex" => some ⟨some read, [], .string, none, false⟩
  | .pointer .., "unsafe_write" | .pointer .., "unsafe_store" | .pointer .., "$write" =>
    some ⟨some read, [⟨.owned, "value", t⟩], .noneType, none, false⟩
  | .pointer .., "unsafe_take_pointee" | .pointer .., "$take" | .pointer .., "unsafe_load" => some ⟨some read, [], t, none, false⟩
  | .pointer .., "unsafe_deinit_pointee" => some ⟨some read, [], .noneType, none, false⟩
  | .pointer .., "copy" => some ⟨some read, [], self, none, false⟩
  | .pointer k o, _ =>
    if castMethods.contains m then some ⟨some read, [], castResult m t k o, none, false⟩ else
    if ["__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__"].contains m then
      some ⟨some read, [anyPointer t "rhs"], .bool, none, false⟩
    else none
  | .held .., "$seen" => some ⟨some read, [], heldViewTy t, some ["self"], false⟩
  | .held .., "copy" => some ⟨some read, [], self, none, false⟩
  | _, _ => none

end MojoGrimoire.Check
