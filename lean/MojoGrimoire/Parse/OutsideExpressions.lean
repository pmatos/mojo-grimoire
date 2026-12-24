import MojoGrimoire.Check.PointerMethods
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.LateLiterals
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Parse.ViewConditional
import MojoGrimoire.Parse.OutsideKeywords
import MojoGrimoire.Parse.OutsideMembers
import MojoGrimoire.Check.ArrayMembers

/-!
The constructs outside the subset that only the types of a program find
(rulings of 2026-12-10 and 2026-12-11):

- a public compile-time member of a value, until compile-time parameters
  are modelled (#977). Only the members of the inferred receiver type
  count (`compileTimeMember`).
- a use of a member of the standard library's `List` whose types the
  model does not have yet, called, read or assigned (#911), until each
  type's own issue models it: the methods that take or give an
  `Optional`, a hasher, a writer, a pointer, an allocation or
  a closure; `__init__` and
  `__deinit__` read without a call; and private methods and fields, such as `_len` and `_realloc` (`unmodelledListMembers`). A name
  that `List` lacks stays `unknownAttribute`, as the compiler reports it;
- a use of a member of an array whose types the model does not have yet
  (`MojoGrimoire.Check.arrayOutsideMembers`), as the ruling on #912 says. A member of that name of a
  struct, or of a value whose type inference does not give, is checked as
  usual;
- a use of a member of a String that the model has no operation for yet,
  such as `s.find(t)`, by the human's ruling of 2026-12-17 on #243
  (`MojoGrimoire.Check.textMemberOutside`);
- a use of a member of a number that the model has no operation for, such as
  `x.__add__(y)` or `x.reduce_max()`, and a conversion `T(…)` of several
  values (#1331);
- a slice of anything but a list, an array and a view (#1225), and a
  `ref` bound to the list a slice gives (#124). One whose parts do not
  fit is left to the checker.

The uses of a range that still need another feature (#239) are found here too. A range initializer is enough to recognize
an annotation naming the overloaded `range`, even when it uses a stored
range or a method that gives one.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core
open MojoGrimoire.Check (callSig findStruct methodSig)

/-- What the typed walk of one body needs: the program as inference reads
it and the type it expects of a returned value
(`FunDecl.inferStart`). -/
structure TypedScope where
  prog : Program
  result : Ty

/-- The members of a text for C, Mojo's `CStringSpan`, that the model lacks
(#1907): those that a use reads without a call. -/
def foreignTextMembers : List Name := ["__len__", "__eq__", "__ne__", "as_bytes", "write_to", "write_repr_to", "copy"]

/-- What a program does with a text for C outside the subset (#1907). -/
def outsideForeignText := "this use of a `CStringSpan`"

/-- A member outside the subset. This includes compile-time members,
uses of a range that depend on another feature, members
of a list or array whose types the model lacks, and a struct's static
method called through a value. -/
def TypedScope.memberOutside (sc : TypedScope) (receiver : Option Ty) (m : Name) (call : Bool) :
    Option String := do
  let t ← receiver
  if compileTimeMember sc.prog t m then return s!"the compile-time member `{m}`"
  if let some r := rangeType? t then return ← rangeMemberOutside r m call
  match t with
  | .list _ =>
    -- A supported call already has its sized name (#1218).
    if unmodelledListMembers.contains m || m == "byte_length" ||
        (!call && (m == "__init__" || m == "__deinit__")) then some (outsideListMember m) else none
  | .array .. =>
    if MojoGrimoire.Check.arrayOutsideMembers.contains m then some (outsideArrayMember m) else none
  | .string =>
    if MojoGrimoire.Check.textMemberOutside false call m then some (outsideStringMember m) else none
  | .listIter (.struct "$text") _ =>
    if MojoGrimoire.Check.spanMemberOutside call m then some s!"the member `{m}` of a `StringSpan`" else none
  | .str _ =>
    if MojoGrimoire.Check.textMemberOutside true call m then some (outsideLiteralMember m) else none
  | .num _ => if unmodelledNumberMembers.contains m then some (outsideNumberMember m) else none
  | .listIter u (.pointer ..) =>
    if u == foreignText && !call && foreignTextMembers.contains m then some outsideForeignText else none
  | .struct "StaticString[]" =>
    if MojoGrimoire.Check.textPointers.contains m then some s!"the member `{m}` of a `StaticString`" else none
  | .struct "Codepoint[]" =>
    if call && MojoGrimoire.Check.unmodelledCodepointMembers.contains m then some s!"the member `{m}` of a `Codepoint`"
    else none
  | .struct "Slice[]" => if m == "indices" then some "the member `indices` of a `Slice`" else none
  | .struct s =>
    if unmodelledFileMember s m && (findStruct sc.prog s).any (·.methods.any (·.name.startsWith "$")) then
      some s!"the member `{m}` of a file or a path" else
    if isVariantName s && unmodelledVariantMembers.contains (m.takeWhile (· != '[')).toString then
      some s!"the member `{m}` of a variant" else
    if (findStruct sc.prog s).any (·.statics.contains m) then
      some "a static method called through a value" else vectorMemberOutside s m
  | _ => none

/-- A postfix on what `len`, `range`, an iteration builtin or a function value
gives, or on a copy of a range, is outside the subset (#206). -/
def outsideBuiltinValue :=
  "a field, element or method of a range's value, or of what a builtin call or a function value gives"

/-- The exclusion for a builtin call or a call of a function value used as a
place. A call that does not resolve is left for the checker. The member of
any other call that returns a value is a place in a temporary that holds the
value (#1599). -/
def TypedScope.boundValue (sc : TypedScope) (env : TyEnv) (e : Expr) : Option String :=
  match e with
  -- A pointer that a C function gives leads to memory of its own (#2086).
  | .callValue (.fn _ (.listIter _ (.pointer ..)) .abiC) .. => none
  | .callValue .. => some outsideBuiltinValue
  | .call f args =>
    if (callSig sc.prog f) matches .error _ && (env.lookup f).isNone && (f == "len" ||
        (MojoGrimoire.Check.builtinIteration sc.prog f &&
          (env.leafTy sc.prog e).any (some · != env.invalidRange)) ||
        (MojoGrimoire.Check.builtinRange sc.prog f && rangeArity args.length))
    then some outsideBuiltinValue else none
  | _ => none

/-- `repr` of a value whose type would name the file of the program. -/
def outsideRepr := "`repr` of a type that names a file"

/-- Whether the place `p` is a member of a value that a call returns, which
no `for ref` loop binds yet; a string literal is a value of its own. -/
def TyEnv.valueRooted (env : TyEnv) (prog : Program) : Place → Bool
  | .deref _ e => !Check.constantOperand e && !env.refResult prog e
  | .field p _ | .index p _ | .transferred p => env.valueRooted prog p
  | .var _ => false

/-- Whether the place `p` is a whole value, no part of one, that no call gives
(`TyEnv.wholeValue?`), such as a list literal. -/
def TyEnv.wholeOperand (env : TyEnv) (prog : Program) : Place → Bool
  | .deref x e => x != movedValue && env.valueRooted prog (.deref x e)
  | _ => false

/-- A `for ref` loop over a member of a value that a call returns is outside
the subset. -/
def outsideValueLoop := "a `for ref` loop over a member of a call that returns a value"

/-- A transfer of a whole value that no call gives is outside the subset. -/
def outsideValueTransfer := "a transfer of the value of an operator or a literal"

/-- The construct outside the subset that the slice `m` of the place `p`
is (#1225). A slice of a list, an array or a view is the checker's. The
slices of other values, but for
those that the compiler rejects for their type, are not modelled. -/
def TypedScope.sliceOutside (sc : TypedScope) (env : TyEnv) (p : Place) (receiver : Option Ty)
    (m : Name) : Option String :=
  (sliced m).bind fun _ =>
    let other := some "a slice of a value that is not a `List`"
    match receiver with
    | some (.list _) | some (.array ..) | some (.listIter _ (.view _)) | some .bool | some .noneType => none
    | some (.struct n) => if MojoGrimoire.Check.hasMethod sc.prog (.struct n) "__getitem__" then other else none
    | none => if (env.lookup (MojoGrimoire.Check.splitPlace p).1).isSome then other else none
    | some _ => other

/-- The construct outside the subset that the member `m` of a list of views of
a text is (#1820), when `t` is the type of one: the model follows what such a
list shows from the text that it was cut from, so nothing may add a view to
the list or take one out. -/
def viewListOutside (t : Option Ty) (m : Name) : Option String :=
  if t.any (fun t => MojoGrimoire.Check.isView t && t matches .list _) && !["__iter__", "__len__"].contains m && !m.startsWith "$" then
    some s!"the member `{m}` of a list of views"
  else none

/-- Whether a list literal of the type `t` holds views. -/
def holdsViews : Ty → Bool
  | t@(.list u) => MojoGrimoire.Check.isView t || MojoGrimoire.Check.isView u
  | .array u _ => MojoGrimoire.Check.isView u
  | t => MojoGrimoire.Check.isView t

/-- What a list literal of views is, which is outside the subset. -/
def outsideViewList := "a list literal of views"

/-- What the copy or the transfer of a list of views is, which is outside the
subset. -/
def outsideViewListCopy := "a copy or a transfer of a list of views"

/-- A reference binding outside the subset. A strided list slice
produces a temporary (#124). -/
def refBindingOutside (prog : Program) (env : TyEnv) : Expr → Option String
  | .method p m _ =>
    if (sliceOf m).any (·.strided) then
      let t := env.placeTy prog p
      if (t.bind rangeType?).isSome || (t.isSome && t == env.invalidRange) then none
      else some "a `ref` bound to the list a slice gives"
    else none
  | _ => none

/-- Check a method from its receiver outwards, using the same signature
for argument exclusions, the result type and any further postfix. -/
def TypedScope.methodOutside (sc : TypedScope) (env : TyEnv) (p : Place) (m : Name)
    (args : List Expr) (receiver : Option String × Option Ty) (checkArgs : List Param → Option String) :
    Option String × Option Ty :=
  let (found, t) := receiver
  let sig := t.bind fun u => (methodSig sc.prog u m args.length).toOption
  (found <|> turnsOutside true m <|> viewListOutside t m <|> sc.memberOutside t m true <|> sc.sliceOutside env p t m <|>
    checkArgs (sig.elim [] (·.params)), env.methodResult t sig args.length)

/-- An operand `e` that is a text for C, where the parameter `prm` does not take
one (#1907). -/
def TypedScope.foreignTextOutside (sc : TypedScope) (env : TyEnv) (prm : Option Param) (e : Expr) : Option String :=
  let given := match e with
    | .place p | .copy p | .transfer p => (env.placeTy sc.prog p).any isForeignText
    | .method _ m _ => m == "as_c_string_span"
    | _ => false
  if given && !prm.any (isForeignText ·.ty) then some outsideForeignText else none

/-- The parameters of the callee `f` with no signature, for its `args`: one that
stands for an error takes a text for C too, so that the error is shown. -/
def foreignTaken (f : Name) (args : List Expr) : List Param :=
  if f == isNotCall || f == "hash" || f.endsWith (noMatchName "") then args.map fun _ => MojoGrimoire.Check.anyPointer foreignText "text"
  else []
/-- What is outside the subset in the call of `f` with `n` arguments: a static
tuple made from nothing or from another number of values than it has elements,
of which some hold nothing (#2060). -/
def staticOutside (f : Name) (n : Nat) : Option String :=
  if isStaticTupleName f && n != 1 then some "a `StaticTuple` with elements that hold no value" else none

/-- A pointer in a tuple or in an optional value is outside the subset
(#1822): the text that names such a type hides what the pointer may point to. -/
def outsideHeldPointer := "a tuple or an `Optional` that holds a pointer"

/-- Whether the type `t` holds a pointer where `holdsPointer` does not see
it. One to memory that no variable is known to hold keeps nothing alive. -/
def hidesPointer : Ty → Bool
  -- The owners of a value are structs, whose text ends in the same letters.
  | .struct s =>
    let count (part : String) := (s.splitOn part).length - 1
    -- A pointer to memory that no variable holds keeps nothing alive (#2086).
    let free := count "UntrackedOrigin]" + count "StaticOrigin]"
    isAppliedName s && count "Pointer[" + count "CStringSpan[" > count s!"{sharedOwner}[" + count s!"{singleOwner}[" + free
  | .list t | .array t _ | .listIter t _ => hidesPointer t
  | _ => false

/-- A pointer to any origin beside a value whose end shows is outside the
subset (#1822): each use of the pointer keeps every variable in scope
alive. -/
def outsideAnyPointer := "a pointer to any origin beside a value that is destroyed"

/-- Whether the type `t` is that of a pointer that may point to any
variable. -/
def pointsAnywhere (t : Ty) : Bool := t matches .listIter _ (.pointer _ .any)

/-- Whether the end of a value of the type `t` runs code. -/
def endShows : Ty → Bool
  | t@(.struct _) => (rangeType? t).isNone
  | .list t | .array t _ => endShows t
  | _ => false

/-- What is outside the subset in a new variable of the type `t`, for the
pointers that it or a variable in scope holds. -/
def TyEnv.pointersOutside (env : TyEnv) (t : Ty) : Option String :=
  if hidesPointer t then some outsideHeldPointer
  else if pointsAnywhere t && env.vars.any (endShows ·.2) || endShows t && env.vars.any (pointsAnywhere ·.2)
  then some outsideAnyPointer else none

/-- What is outside the subset in an argument passed for the parameter `prm`,
for the pointers that it holds. -/
def TyEnv.pointerArgOutside (env : TyEnv) (prm : Option Param) : Option String :=
  if prm.any (pointsAnywhere ·.ty) && env.vars.any (endShows ·.2) then some outsideAnyPointer else none

/-- A variable of a view with no first value is outside the subset (#1225):
nothing tells which elements it may show. -/
def outsideLateView := "a variable of a view with no initial value"

/-- A conditional expression whose arms are not all known views is outside the
subset (`TyEnv.knownViews`, #1225). -/
def outsideViewConditional := "a conditional expression with a view as one of its values"

/-- What a t-string is that a list, a tuple or a call keeps while what it refers
to can change or die, which is outside the subset (#1820). -/
def outsideTemplate := "a t-string with a hole, held by another value"

/-- Whether one of `es` is a t-string as a value that shows a value that can
change, or that dies with it: a t-string holds references, and the model's value
only its text. An argument of a function lives as long as the call, so there
only a hole with a struct counts, which writes itself, and one that shares a
variable with another argument. -/
def TypedScope.heldTemplate (sc : TypedScope) (env : TyEnv) (argument : Bool) (es : List Expr) : Bool :=
  let root : Expr → Option Name
    | .place p | .transfer p | .copy p => some (MojoGrimoire.Check.splitPlace p).1
    | _ => none
  es.any fun
    | .call f [.call "String" args] => isTemplateValue f && (splitLayout args).2.any fun e =>
      !(e matches .str _ | .int _ | .num _ | .bool _) && (!argument ||
        (inferExpr sc.prog env .unknown e).2.any (· matches .struct _) ||
        (root e).any fun x => es.any (root · == some x))
    | _ => false

mutual
/-- The first construct outside the subset and the type of the place.
Carry the type up the path as in `TyEnv.placeTy` so each access examines
its receiver once, even in a chain of subscripts. An unknown type
does not stop the search in the index expressions. -/
def Place.typedOutside (sc : TypedScope) (env : TyEnv) : Place → Option String × Option Ty
  | .var x => (none, env.lookup x)
  | .field p f =>
    let (found, t) := Place.typedOutside sc env p
    (found <|> sc.memberOutside t f false,
      t.bind fun u => (MojoGrimoire.Check.fieldOf sc.prog u f).toOption)
  | .index p i =>
    let (found, t) := Place.typedOutside sc env p
    (found <|> Expr.typedOutside sc env i, env.indexResult t)
  | .transferred p =>
    let r := Place.typedOutside sc env p
    (if env.wholeOperand sc.prog p then some outsideValueTransfer else r.1, r.2)
  | .deref _ (.method p m args) =>
    sc.methodOutside env p m args (Place.typedOutside sc env p) (Expr.listTypedOutside sc env args ·)
  | .deref x e =>
    let t := if let .str s := e then some (Ty.str s) else env.placeTy sc.prog (.deref x e)
    let range := if let .copy q := e then ((env.placeTy sc.prog q).bind rangeType?).isSome else false
    (Expr.typedOutside sc env e <|> sc.boundValue env e <|> (if range then some outsideBuiltinValue else none), t)

/-- The first construct outside the subset in the inferred expression `e`,
in the order of its text. -/
def Expr.typedOutside (sc : TypedScope) (env : TyEnv) : Expr → Option String
  | .int _ | .num _ | .bool _ | .str _ => none
  | .place (.var _) => none
  | .transfer (.var x) | .copy (.var x) =>
    if (env.lookup x).any fun t => MojoGrimoire.Check.isView t && t matches .list _ then some outsideViewListCopy else none
  | .transfer p =>
    if env.wholeOperand sc.prog p then some outsideValueTransfer else (Place.typedOutside sc env p).1
  | .place p | .copy p => (Place.typedOutside sc env p).1
  | .funRef f => functionValueOutside sc.prog f
  | .callValue t c args =>
    let params := match t with
      | .fn ps _ _ => MojoGrimoire.Check.fnParamList ps
      | _ => []
    foreignOutside sc.prog t c <|> Expr.typedOutside sc env c <|> Expr.listTypedOutside sc env args params
  | .call "$if" [c, a, b] =>
    let shown := [a, b].map fun e => (inferExpr sc.prog env .unknown e).2
    if shown.any (·.any MojoGrimoire.Check.isView) && !env.knownViews sc.prog a b then
      some outsideViewConditional
    else Expr.listTypedOutside sc env [c, a, b] []
  | .call f args =>
    let sig := if (env.lookup f).isSome then none else (callSig sc.prog f).toOption
    let receiver := if MojoGrimoire.Check.stringLiteralCall f then Ty.str "" else .string
    let member := (MojoGrimoire.Check.stringMethod f).bind (sc.memberOutside (some receiver) · true)
    if !isTemplateValue f && sc.heldTemplate env (!isAppliedName f) args then some outsideTemplate else
    (keywordName? f).map outsideKeyword <|> staticOutside f args.length <|> indicesOutside f <|> iteratorOutside f <|> (if f == unnamedRepr then some outsideRepr else none) <|>
      turnsOutside (env.lookup (calleeName f)).isSome f <|>
      member <|> numberCallOutside sc.prog f args <|> env.rangeCallOutside sc.prog f args <|> Expr.listTypedOutside sc env args (sig.elim (foreignTaken f args) (·.params))
  | .method p m args =>
    if sc.heldTemplate env true (.place p :: args) then some outsideTemplate else
    (sc.methodOutside env p m args (Place.typedOutside sc env p) (Expr.listTypedOutside sc env args ·)).1
  | .unary _ a => Expr.typedOutside sc env a
  | .binary _ a b =>
    Expr.typedOutside sc env a <|> Expr.typedOutside sc env b <|>
      sc.foreignTextOutside env none a <|> sc.foreignTextOutside env none b
  | .list t es | .listInit t es =>
    Expr.listTypedOutside sc env es <|>
      if holdsViews t then some outsideViewList else if sc.heldTemplate env false es then some outsideTemplate else none
  | .withDrops e _ _ _ | .temp _ e => Expr.typedOutside sc env e

/-- Walk the expressions and their matching parameters in source order. -/
def Expr.listTypedOutside (sc : TypedScope) (env : TyEnv) (es : List Expr)
    (params : List Param := []) : Option String :=
  match es with
  | [] => none
  | e :: es => Expr.typedOutside sc env e <|> env.rangeArgOutside sc.prog params.head? e <|> env.lateLiteral sc.prog e es <|>
      env.pointerArgOutside params.head? <|> sc.foreignTextOutside env params.head? e <|>
      Expr.listTypedOutside sc env es params.tail
end

end MojoGrimoire.Parse
