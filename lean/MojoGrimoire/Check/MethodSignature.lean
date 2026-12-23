import MojoGrimoire.Check.Errors
import MojoGrimoire.Check.ArrayMembers
import MojoGrimoire.Core.Slice
import MojoGrimoire.Core.RangeType
import MojoGrimoire.Check.ByteLength

/-!
The signature of a call, what a call needs to know of what it calls, and
the signatures of the methods of a list and of an array, which the
standard library declares and the program cannot (#427, #912).
`MojoGrimoire.Check.Env` finds the signature of each call and method call
from them.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The error of a call whose arguments do not bind (`Misbinding`): a wrong
number of arguments, for a missing or an extra one, or a keyword that fills
no parameter. The number of arguments may be right for the first. -/
def _root_.MojoGrimoire.Core.Misbinding.error : Misbinding → CheckError
  | .missing x => .arityMismatch x 1 0
  | .extra => .arityMismatch "" 0 1
  | .unexpected x => .unexpectedKeyword x

/-- What a call needs to know of what it calls, Mojo's signature: the
parameter that takes the receiver of a method, `none` for a function or a
construction; the other parameters; the result; and, for a result that is a
reference, the parameters it points into, Mojo's `ref [a, b]`. `generic`
holds when the result has a generic type, an element of a list: Mojo builds
it in place whatever type it stands for. -/
structure Signature where
  self : Option Param
  params : List Param
  result : Ty
  origin : Option (List Name)
  generic : Bool

/-- The parameters of a signature, its receiver's first. -/
def Signature.allParams (sig : Signature) : List Param :=
  sig.self.toList ++ sig.params

/-- Whether a value of type `t` is a view (#1225). -/
def isView : Ty → Bool
  | .listIter _ (.view _) => true
  | _ => false

/-- The parameter `prm` as the caller of `fd` meets it: a view whose origin
the result has, `s.origin`, gives the result what it can do to its elements,
as a `ref` parameter does. -/
def originParam (fd : FunDecl) (prm : Param) : Param :=
  if isView prm.ty && fd.origin.any (·.contains prm.name) then { prm with conv := .ref } else prm

/-- The signature of a function or method. Remove the `out` result
(`FunDecl.resultOut`) before separating the receiver from a method's
other inputs. The result can precede the receiver. -/
def funSig (fd : FunDecl) (method : Bool) : Signature :=
  let result := fd.resultOut
  let inputs := match result with
    | some _ => fd.params.filter (·.conv != .out)
    | none => fd.params.map (originParam fd)
  let ps := if method then inputs.tail else inputs
  let self := if method then inputs.head? else none
  match result with
  | some out => ⟨self, ps, out.ty, none, false⟩
  | none => ⟨self, ps, fd.result, fd.origin, false⟩

/-- Whether the element type `u` is one that the model's comparison of two
sequences covers: `Int`, `Bool`, `String`, `None`, a thin function type or a
sequence of such. `None` and functions fail the comparison constraint. An
element type that holds a struct is the next part of #166. -/
def seqElem : Ty → Bool
  | .num _ | .bool | .string | .noneType | .fn .. => true
  | .list u | .array u _ => seqElem u
  | _ => false

/-- The signature of the slice `s` of a value of type `self` that holds
elements of type `t` (#1225): it takes each written part as an `Int`, or as
`None` or an `Optional[Int]` when it has that type; a list literal bound has no type to fit, so
that inference keeps it for `sliceMisfit`. A strided slice takes its value
`read` and gives a new list. A contiguous one takes it by `ref` and gives a
view into it. An assignment to a slice has the
same parts and no result: the checker rejects it once they fit
(`MojoGrimoire.Check.afterMethod`). -/
def sliceOn (self t : Ty) (s : Slice) : Signature :=
  let parts : List Param := s.written.map fun (n, p) => ⟨.read, n, match p with
    | .noneTyped => .noneType
    | .optional => .struct "Optional[Int]"
    | .unfit => .unknown
    | _ => .int⟩
  if s.strided then ⟨some ⟨.read, "self", self⟩, parts, .list t, none, false⟩
  else ⟨some ⟨.ref, "self", self⟩, parts, .listIter t (.view .inferred), some ["self"], false⟩

/-- The signature of the slice `s` of a list of elements of type `t`. -/
def sliceSig (t : Ty) (s : Slice) : Signature := sliceOn (.list t) t s

/-- The signature of the contiguous slice that the name `m` is, or of an
assignment to one, on a value of type `self` that holds elements of type
`t`. An array and a view have no strided slice. -/
def contiguousMethod (self t : Ty) (m : Name) : Option Signature :=
  ((sliceOf m).filter (!·.strided)).map (sliceOn self t) <|>
    ((storeOf m).filter (!·.strided)).map fun s =>
      { sliceOn self t s with result := .noneType, origin := none }

/-- The signature of the slice, or of the assignment to one, that the name
`m` is, on a list of elements of type `t`. -/
def sliceMethod (t : Ty) (m : Name) : Option Signature :=
  (sliceOf m).map (sliceSig t) <|>
    (storeOf m).map fun s => { sliceSig t s with result := .noneType, origin := none }

/-- The length of the array passed as a span to `extend`. Inference records
it in the method name, as it does for `concat` (#907). -/
def extendSpanLength (m : Name) : Option Nat :=
  if m.startsWith "extend$" then (m.drop 7).toString.toNat? else none

/-- The source name of a specialized List method, including `index`
with a stop expression of type `None`. -/
def listMethodName (m : Name) : Name :=
  if m == "index$none" then "index" else if m.startsWith "extend$" then "extend" else m

/-- A list search supplies fresh integer storage even as a receiver. -/
def searchResult (t : Option Ty) (m : Name) : Bool :=
  listMethodName m == "index" && (t matches some (.list _))

/-- Capacity and private storage methods. Each returns a value with no
memory origin, including the methods that give `None` (#909, #1223). -/
def storageMethod (m : Name) : Bool :=
  ["capacity", "reserve", "_realloc", "_grow_amortized", "_unchecked_grow",
   "_unsafe_assume_destroyed_and_deallocate", "_annotate_new", "_annotate_delete",
   "_annotate_increase", "_annotate_shrink"].contains m

/-- List methods whose bare forms have a closure diagnostic (#935).
Other members keep the subset decisions of their own tickets. -/
def boundListMethod (m : Name) : Bool :=
  storageMethod m || ["index", "__iter__", "__reversed__"].contains m

/-- A borrowed traversal keeps the origin of its list. A copy shares
the origin, and a loop takes its own cursor. The two internal operations
read the length and borrow one element without making a copy (#1214). -/
def iteratorMethod (u : Ty) (k : ListTraversal) (m : Name) : Option Signature :=
  let t := Ty.listIter u k
  let read : Param := ⟨.read, "self", t⟩
  if k == .consuming then
    match m with
    | "$remaining" => some ⟨some read, [], .bool, none, false⟩
    | "__iter__" => some ⟨some { read with conv := .owned }, [], t, none, false⟩
    | "$takeFirst" => some ⟨some { read with conv := .mutable }, [], u, none, false⟩
    | _ => none
  else match m with
  | "__iter__" | "$moveIterator" | "copy" => some ⟨some read, [], t, some ["self"], false⟩
  | "$positions" => some ⟨some read, [], (RangeType.mk .zero .int).ty, none, false⟩
  | "$element" =>
    some ⟨some read, [⟨.read, "index", .int⟩], u, some ["self"], false⟩
  | _ => none

/-- The signature of the method `m` of a list of elements of type `t` when
it is called with `n` arguments. `append` takes an element and gives
nothing. `extend` consumes another list, reads a view or an array of the length
`extendSpanLength` gives as a span, or reads an `Int` on a list of
`Int`s. Each takes the list `mut` and gives nothing. `pop` gives an element, and has two overloads: `pop()` takes
nothing, and `pop(i)` takes an `Int`, which the overload for any number of
arguments other than zero also takes. `insert` takes an `Int` and an
element, and `clear` and `reverse` nothing; these change the list, and so
take their `self` `mut`. `__len__` gives an `Int` and `__bool__` a `Bool`,
`capacity` reads the allocated size, `reserve` takes the list `mut` and an `Int`,
`index` searches for a borrowed element within optional bounds,
and `count` and `__contains__` take an element `read` and give an `Int`
and a `Bool`; these take their `self` `read`. `count` and `__contains__`
need elements that conform to `Equatable`, which `methodCall` checks
after matching their arguments (#194).
`__getitem__` takes an `Int` and has several overloads; inference makes
a call of it with one argument a subscript of the list
(`MojoGrimoire.Parse.listSubscript`), so the checker meets only its
misfits. `swap_elements` takes two `Int`s, `shrink` one, and `unsafe_set`
an `Int` and an element `var`; these take their `self` `mut` and give
nothing. `__init__` gives a new list and leaves the receiver as it is; its
arguments are checked as those of `List[t](…)` are
(`MojoGrimoire.Check.checkListSource`), so the signature has no
parameters. `__deinit__` takes nothing and gives nothing, and takes its `self`
`deinit`, as a struct's destructor does, so a call `p^.__deinit__()`
consumes the list and destroys its elements. `resize` takes an `Int` and an element `read`, which it copies
and which is passed by reference whatever its type
(`MojoGrimoire.Check.genericLocs`), takes its `self` `mut`, and has
several overloads; it needs elements that
can be copied (`MojoGrimoire.Check.methodSig`). `unsafe_get` takes an
`Int` and gives an element, as `__getitem__` does, but has one signature;
inference makes most of its calls a subscript of the list too (#910).
`byte_length` takes `self` `read` and gives an `Int`, under the name that
inference gives it (`byteLengthName`, #1218). A slice has the signature of `sliceSig`. -/
def listMethod (t : Ty) (m : Name) (n : Nat) : Option Signature :=
  let self : Param := ⟨.mutable, "self", .list t⟩
  let read : Param := ⟨.read, "self", .list t⟩
  match m, n with
  | "_realloc", _ => some ⟨some self, [⟨.read, "new_capacity", .int⟩], .noneType, none, false⟩
  | "_grow_amortized", _ => some ⟨some self, [⟨.read, "min_capacity", .int⟩], .noneType, none, false⟩
  | "_unchecked_grow", _ =>
    some ⟨some self, [⟨.read, "new_length", .int⟩, ⟨.read, "fill", t⟩], .noneType, none, false⟩
  | "_annotate_new", _ | "_annotate_delete", _ | "_annotate_increase", 0 =>
    some ⟨some read, [], .noneType, none, false⟩
  | "_annotate_increase", _ => some ⟨some read, [⟨.read, "n", .int⟩], .noneType, none, false⟩
  | "_annotate_shrink", _ => some ⟨some read, [⟨.read, "old_size", .int⟩], .noneType, none, false⟩
  | "reserve", _ => some ⟨some self, [⟨.read, "capacity", .int⟩], .noneType, none, false⟩
  | "__iter__", _ | "__reversed__", _ =>
    some ⟨some read, [], .listIter t (if m == "__reversed__" then .backward else .forward), some ["self"], false⟩
  | "$intoIter", _ =>
    some ⟨some { self with conv := .owned }, [], .listIter t .consuming, none, false⟩
  | "$takeFirst", _ => some ⟨some self, [], t, none, false⟩
  | "append", _ => some ⟨some self, [⟨.owned, "value", t⟩], .noneType, none, false⟩
  | "extend", _ => some ⟨some self, [⟨.owned, "other", .list t⟩], .noneType, none, false⟩
  | "extend$view", _ =>
    some ⟨some self, [⟨.read, "other", .listIter t (.view .inferred)⟩], .noneType, none, false⟩
  | "extend$int", _ =>
    if t == .int then some ⟨some self, [⟨.read, "value", .int⟩], .noneType, none, false⟩ else none
  | "pop", 0 => some ⟨some self, [], t, none, true⟩
  | "pop", _ => some ⟨some self, [⟨.read, "i", .int⟩], t, none, true⟩
  | "insert", _ => some ⟨some self, [⟨.read, "i", .int⟩, ⟨.owned, "value", t⟩], .noneType, none, false⟩
  | "clear", _ => some ⟨some self, [], .noneType, none, false⟩
  | "reverse", _ => some ⟨some self, [], .noneType, none, false⟩
  | "capacity", _ | "__len__", _ => some ⟨some read, [], .int, none, false⟩
  | "__bool__", _ => some ⟨some read, [], .bool, none, false⟩
  | "index", _ | "index$none", _ =>
    let stop := if m == "index$none" then Ty.noneType else .int
    let bounds : List Param := [⟨.read, "start", .int⟩, ⟨.read, "stop", stop⟩]
    some ⟨some read, ⟨.read, "value", t⟩ :: bounds.take (n - 1), .int, none, false⟩
  | "count", _ => some ⟨some read, [⟨.read, "value", t⟩], .int, none, false⟩
  | "__contains__", _ =>
    some ⟨some read, [⟨.read, "value", t⟩], .bool, none, false⟩
  | "__getitem__", _ => some ⟨some read, [⟨.read, "idx", .int⟩], t, none, true⟩
  | "swap_elements", _ =>
    some ⟨some self, [⟨.read, "elt_idx_1", .int⟩, ⟨.read, "elt_idx_2", .int⟩], .noneType, none, false⟩
  | "shrink", _ => some ⟨some self, [⟨.read, "new_length", .int⟩], .noneType, none, false⟩
  | "resize", _ =>
    some ⟨some self, [⟨.read, "new_length", .int⟩, ⟨.read, "value", t⟩], .noneType, none, false⟩
  | "unsafe_get", _ => some ⟨some read, [⟨.read, "idx", .int⟩], t, none, true⟩
  | "unsafe_set", _ =>
    some ⟨some self, [⟨.read, "idx", .int⟩, ⟨.owned, "value", t⟩], .noneType, none, false⟩
  | "__init__", _ => some ⟨none, [], .list t, none, false⟩
  | "__deinit__", _ | "_unsafe_assume_destroyed_and_deallocate", _ =>
    some ⟨some ⟨.deinit, "self", .list t⟩, [], .noneType, none, false⟩
  | _, _ => match extendSpanLength m with
    | some j => some ⟨some self, [⟨.read, "other", .array t j⟩], .noneType, none, false⟩
    | none => if (byteLengthSize m).isSome then some ⟨some read, [], .int, none, false⟩ else sliceMethod t m

/-- The element type `u` when the call of the method `m` on a value of type
`t` is `__init__` on a list of `u`, which makes a new list (#1222). -/
def listInitElem : Ty → Name → Option Ty
  | .list u, "__init__" => some u
  | _, _ => none

/-- Whether the place `p` holds a subscript, a call or a transfer, so that a call
of `__init__` on it evaluates it: `__init__` reads no other receiver. -/
def evaluatedReceiver : Place → Bool
  | .var _ => false
  | .field p _ => evaluatedReceiver p
  | .deref .. | .index .. | .transferred _ => true

/-- The parameters, given the call's signature, and the operands that a
call of the method `m` with the arguments `args`, on the place `q` of type
`t`, builds its result from: the receiver and the arguments, but for
`__init__` on a list, whose one argument is passed by `ref`, as that of
`List[u](…)` is, and whose receiver is none. -/
def builtOperands (t : Ty) (m : Name) (q : Place) (args : List Expr) :
    (Signature → List Param) × List Expr :=
  match listInitElem t m with
  | some u => (fun _ => [⟨.ref, "iterable", .list u⟩], args)
  | none => (Signature.allParams, .place q :: args)

/-- Whether a call of the method `m` on the place `p` evaluates the
receiver: every call but `__init__` on a place with no subscript or
transfer (`evaluatedReceiver`), which only names the receiver's type. -/
def receiverEvaluated (p : Place) (m : Name) : Bool := m != "__init__" || evaluatedReceiver p

/-- The signature of the method `m` of an array of `k` elements of type
`t` (#912): `__len__`, `__contains__` and `__getitem__` as a list's, with
the array `read`; `unsafe_get`, which inference names `arrayGetName`, takes
the array `ref`, gives a reference into it, and has one signature; and `concat`, which consumes
the array and another of `j` elements (`concatLength`), and gives one of
`k + j`. The index of `unsafe_get` takes any `Indexer`, a generic type,
so the compiler passes it by reference and immutably: a location passed
beside the array, which it may not alias when the array is passed
mutably (`methodArgLocs`). A `for` traverses an array as it does a list, by
two methods that no program can name. -/
def arrayMethod (t : Ty) (k : Nat) (m : Name) : Option Signature :=
  let self : Param := ⟨.read, "self", .array t k⟩
  if m == arrayGetName then
    some ⟨some ⟨.ref, "self", .array t k⟩, [⟨.read, "idx", .int⟩], t, some ["self"], true⟩
  else if m == "$iterate" then some ⟨some self, [], .listIter t .forward, some ["self"], false⟩
  else if m == "$intoIter" then
    some ⟨some { self with conv := .owned }, [], .listIter t .consuming, none, false⟩
  else match concatLength m, m, listMethod t m 1 with
  | some j, _, _ => some ⟨some ⟨.owned, "self", .array t k⟩, [⟨.owned, "rhs", .array t j⟩],
      .array t (k + j), none, false⟩
  | none, "__contains__", some s => some { s with self := some self }
  | none, "__len__", some s | none, "__getitem__", some s => some { s with self := some self }
  | _, _, _ => contiguousMethod (.array t k) t m

/-- The signature of `copy`, the method that `p.copy()` calls on a value
of type `t`: it takes its receiver `read`, and nothing else. The parser
reads `p.copy()` as a copy, so a call of it as a method has arguments, too
many: the compiler reports that once it has typed them (#410). -/
def copySig (t : Ty) : Signature :=
  ⟨some ⟨.read, "self", t⟩, [], t, none, false⟩

/-- Look up a range method by name before specializing its signature.
Only the strided initializer depends on the argument count. Its fourth
argument, the exhaustion flag, is optional (#239). -/
def rangeMethodBuilder : Name → Option (RangeType → Nat → Signature)
  | "__iter__" => some fun r _ => copySig r.ty
  | "__len__" => some fun r _ => { (copySig r.ty) with result := .int }
  | "__next__" => some fun r _ => ⟨some ⟨.mutable, "self", r.ty⟩, [], r.elem, none, false⟩
  | "__getitem__" => some fun r _ =>
    { (copySig r.ty) with params := [⟨.read, "idx", .int⟩], result := r.elem }
  | "__init__" => some fun r n =>
    let fields := match r.form with
      | .zero => r.fields.tail
      | .sequential => r.fields
      | .strided => r.fields.take (if n == 4 then 4 else 3)
    { (copySig r.ty) with params := fields.map fun (name, t) => ⟨.read, name, t⟩ }
  | "__deinit__" => some fun r _ => { (copySig r.ty) with result := .noneType }
  | _ => none

/-- A bound method cannot be assigned as a field. Ranges also have the
ordinary `copy` method that is available to copyable types. -/
def boundRangeMethod (m : Name) : Bool :=
  m == "copy" || (rangeMethodBuilder m).isSome

/-- The signature for this receiver type and argument count. -/
def rangeMethod (r : RangeType) (m : Name) (n : Nat) : Option Signature :=
  (rangeMethodBuilder m).map fun build => build r n

/-- The methods with multiple overloads. A misfit on any of them
reports that no declaration fits the call. -/
def overloaded (t : Ty) (m : Name) : Bool :=
  t matches .list _ && (m == "pop" || m == "__iter__" || m == "resize" || listMethodName m == "extend") ||
    t matches .list _ | .array .. | .listIter _ (.view _) && getterName m == "__getitem__" ||
    t matches .listIter _ (.view _) &&
      ["__eq__", "__ne__", "__contains__", "__eq__$list", "__ne__$list"].contains m ||
    (rangeType? t).isSome && m == "__init__"

/-- Whether the type `t` has the method `m` as the method of a comparison
of two sequences (#236): an array has the six comparison methods, and a
list `__eq__` and `__ne__`, when its element type is one that the model
covers (`seqElem`). A list has no order, so it lacks the others. -/
def seqMethod (t : Ty) (m : Name) : Bool :=
  match t with
  | .array u _ => m ∈ ["__lt__", "__le__", "__gt__", "__ge__", "__eq__", "__ne__"] && seqElem u
  | .list u => (m == "__eq__" || m == "__ne__") && seqElem u
  | _ => false

/-- The signature of a sequence's comparison method (#236): it takes its
receiver and its other operand `read`, as the operator of the comparison
passes both by reference, and gives a `Bool`. -/
def seqMethodSig (t : Ty) : Signature :=
  ⟨some ⟨.read, "self", t⟩, [⟨.read, "other", t⟩], .bool, none, false⟩

end MojoGrimoire.Check
