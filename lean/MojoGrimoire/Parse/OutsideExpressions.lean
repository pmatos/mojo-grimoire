import MojoGrimoire.Parse.UndeclaredNames
import MojoGrimoire.Check.CodepointMembers
import MojoGrimoire.Check.PointerMethods
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Parse.ViewConditional
import MojoGrimoire.Parse.OutsideKeywords
import MojoGrimoire.Parse.OutsideMembers
import MojoGrimoire.Parse.OutsidePointers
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

The uses of a range that still need another feature (#239) are found here too.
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
uses of a range that depend on another feature, and members
of a list or array whose types the model lacks. -/
def TypedScope.memberOutside (sc : TypedScope) (receiver : Option Ty) (m : Name) (call : Bool) :
    Option String := do
  let t ← receiver
  if !call && (MojoGrimoire.Check.boundMethod? sc.prog t m).isSome then none
  let literal := t matches .str _
  let called := call && (literal || t == .string) && (MojoGrimoire.Check.calledValue? literal m).isSome
  if !called && compileTimeMember sc.prog t m then return s!"the compile-time member `{m}`"
  if let some r := rangeType? t then return ← rangeMemberOutside r m call
  match t with
  | .list _ =>
    -- A supported call already has its sized name (#1218).
    if unmodelledListMembers.contains m || m == "byte_length" then some (outsideListMember m) else none
  | .array .. =>
    if MojoGrimoire.Check.arrayOutsideMembers.contains m then some (outsideArrayMember m) else none
  | .string =>
    if MojoGrimoire.Check.textMemberOutside false call m then some (outsideStringMember m) else none
  | .listIter (.struct "$text") _ =>
    if MojoGrimoire.Check.spanMemberOutside call m then some s!"the member `{m}` of a `StringSpan`" else none
  | .listIter _ (.view _) =>
    if unmodelledViewMembers.contains m then some s!"the member `{m}` of a view" else none
  | .str _ =>
    if MojoGrimoire.Check.textMemberOutside true call m then some (outsideLiteralMember m) else none
  | .num _ => if unmodelledNumberMembers.contains m then some (outsideNumberMember m) else none
  | .listIter u (.pointer ..) =>
    if u == foreignText && !call && foreignTextMembers.contains m then some outsideForeignText else none
  | .struct "StaticString[]" =>
    if m == "unsafe_ptr_mut" || !call && MojoGrimoire.Check.spanMemberOutside false m then
      some s!"the member `{m}` of a `StaticString`" else none
  | .struct "Codepoint[]" =>
    if call && MojoGrimoire.Check.unmodelledCodepointMembers.contains m then some s!"the member `{m}` of a `Codepoint`"
    else none
  | .struct s =>
    if unmodelledFileMember s m && (findStruct sc.prog s).any (·.methods.any (·.name.startsWith "$")) then
      some s!"the member `{m}` of a file or a path" else
    vectorMemberOutside s m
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
  | .call f _ =>
    if (callSig sc.prog f) matches .error _ && (env.lookup f).isNone && (f == "len" ||
        (MojoGrimoire.Check.builtinIteration sc.prog f && !MojoGrimoire.Check.builtinRange sc.prog f &&
          (env.leafTy sc.prog e).any (some · != env.invalidRange)))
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

/-- A `for ref` loop over a member of a value that a call returns is outside
the subset. -/
def outsideValueLoop := "a `for ref` loop over a member of a call that returns a value"

/-- The construct outside the subset that the slice `m` of the place `p`
is (#1225). A slice of a list, an array, a view, a number or a vector is the checker's. The
slices of other values, but for
those that the compiler rejects for their type, are not modelled. -/
def TypedScope.sliceOutside (sc : TypedScope) (env : TyEnv) (p : Place) (receiver : Option Ty)
    (m : Name) : Option String :=
  (sliced m).bind fun _ =>
    let other := some "a slice of a value that is not a `List`"
    match receiver with
    | some (.list _) | some (.array ..) | some (.listIter _ (.view _)) | some .bool | some .noneType | some (.num _) => none
    | some (.struct n) => if isVectorName n || isDictTy (.struct n) then none else if MojoGrimoire.Check.hasMethod sc.prog (.struct n) "__getitem__" then other else none
    | none => if (env.lookup (MojoGrimoire.Check.splitPlace p).1).isSome then other else none
    | some _ => other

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
  -- A number's `__hash__` is modelled, so a call with one argument is wrong.
  let member := if m == "__hash__" && args.length == 1 then none else sc.memberOutside t m true
  (found <|> env.typeMemberOutside sc.prog p m (some args.length) <|> member <|> sc.sliceOutside env p t m <|>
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

/-- A variable of a view with no first value is outside the subset (#1225):
nothing tells which elements it may show. -/
def outsideLateView := "a variable of a view with no initial value"

/-- A conditional expression whose arms are not all known views is outside the
subset (`TyEnv.knownViews`, #1225). -/
def outsideViewConditional := "a conditional expression with a view as one of its values"

/-- A value that holds a view and is no list, tuple, optional value or hasher is outside the subset (#1820): the
text that names its type hides what the view shows. A text for C points to what
it shows, so it is none. -/
def hiddenView (f : Name) : Option String :=
  if !f.startsWith "$" && (f.splitOn heldSlotStart).length == 1 && !(["_", "Tuple[", "Optional[", "Hasher[", "Set[", "SetLiteral[", "Dict[", "DictEntry[", "DictKeyError["].any (f.startsWith ·)) && ((f.replace "CStringSpan[" "").splitOn "StringSpan[").length > 1 then some "a collection that holds a view" else none

mutual
/-- The first construct outside the subset and the type of the place.
Carry the type up the path as in `TyEnv.placeTy` so each access examines
its receiver once, even in a chain of subscripts. An unknown type
does not stop the search in the index expressions. -/
def Place.typedOutside (sc : TypedScope) (env : TyEnv) : Place → Option String × Option Ty
  | .var x => (none, env.lookup x)
  | .field p f =>
    let (found, t) := Place.typedOutside sc env p
    (found <|> env.typeMemberOutside sc.prog p f none <|> sc.memberOutside t f false,
      t.bind fun u => (MojoGrimoire.Check.fieldOf sc.prog u f).toOption)
  | .index p i =>
    let (found, t) := Place.typedOutside sc env p
    (found <|> Expr.typedOutside sc env i, env.indexResult t)
  | .transferred p =>
    Place.typedOutside sc env p
  | .deref _ (.method p m args) =>
    sc.methodOutside env p m args (Place.typedOutside sc env p) (Expr.listTypedOutside sc env args ·)
  | .deref x e =>
    let t := if let .str s := e then some (Ty.str s) else env.placeTy sc.prog (.deref x e) <|>
      if e matches .call .. | .method .. || writtenNumber e then none else (inferExpr sc.prog env .unknown e).2
    let range := if let .copy q := e then ((env.placeTy sc.prog q).bind rangeType?).isSome else false
    (Expr.typedOutside sc env e <|> sc.boundValue env e <|> (if range then some outsideBuiltinValue else none), t)

/-- The construct that the call `f(args)` is when it reads a truth value of MLIR, `Bool(x)` (#2505). -/
def TyEnv.truthOutside (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : Option String :=
  match ["Bool", methodCallee "Bool" "__init__"].any (f == noMatchName ·), args with
  | true, [a] => if (inferExpr prog env .unknown a).2 == some (.struct otherMlirName) then some "a truth value of MLIR" else none
  | _, _ => none

/-- The first construct outside the subset in the inferred expression `e`,
in the order of its text. -/
def Expr.typedOutside (sc : TypedScope) (env : TyEnv) : Expr → Option String
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => none
  | .place (.var _) => none
  | .transfer (.var _) | .copy (.var _) => none
  | .place p | .copy p => (Place.typedOutside sc env p).1
  | .transfer p => if env.namesMember sc.prog p then none else (Place.typedOutside sc env p).1
  | .callValue t c args =>
    -- That nothing here has the name of what is called is the error, whatever the arguments are.
    let unimported := match c with
      | .place (.index (.var g) _) => importedGenerics.contains g && !sc.prog.imported.contains g &&
          (env.lookup g).isNone && (MojoGrimoire.Check.findStruct sc.prog g).isNone
      | _ => false
    if unimported || c matches .place _ && Expr.hasUndeclared sc.prog env c then none else
    let params := match t with
      | .fn ps _ _ => MojoGrimoire.Check.fnParamList ps
      | _ => []
    -- The names of its arguments say nothing before the type of the value is known.
    let names := if t == .unknown then args.filterMap fun e => (splitKeyword e).1.map outsideKeyword else []
    foreignOutside sc.prog t c <|> Expr.typedOutside sc env c <|>
      (Expr.listTypedOutside sc env args params).filter (!names.contains ·)
  | .call "$if" [c, a, b] =>
    let shown := [a, b].map fun e => (inferExpr sc.prog env .unknown e).2
    if shown.any (·.any MojoGrimoire.Check.isView) && !env.knownViews sc.prog a b then
      some outsideViewConditional
    else Expr.listTypedOutside sc env [c, a, b] []
  -- What a method takes for the closures in its receiver is written nowhere.
  | .call "$enter" (m :: _) => Expr.typedOutside sc env m
  | .call "$onExit" _ => none
  | .call f args =>
    let sig := if (env.lookup f).isSome then none else (callSig sc.prog f).toOption
    let receiver := if MojoGrimoire.Check.stringLiteralCall f then Ty.str "" else .string
    let member := (MojoGrimoire.Check.stringMethod f).bind (sc.memberOutside (some receiver) · true)
    env.truthOutside sc.prog f args <|> env.keptCallOutside f args <|> (keywordName? f).map outsideKeyword <|> staticOutside f args.length <|> hiddenView f <|> indicesOutside f <|> iteratorOutside f <|> (if f == unnamedRepr then some outsideRepr else none) <|>
      member <|> numberCallOutside sc.prog f args <|> env.rangeCallOutside sc.prog f args <|> Expr.listTypedOutside sc env args (if f == "hash" then foreignTaken f args else sig.elim (foreignTaken f args) (·.params))
  | .method p m args =>
    (sc.methodOutside env p m args (Place.typedOutside sc env p) (Expr.listTypedOutside sc env args ·)).1
  | .unary _ a => Expr.typedOutside sc env a
  | .binary _ a b =>
    Expr.typedOutside sc env a <|> Expr.typedOutside sc env b <|>
      sc.foreignTextOutside env none a <|> sc.foreignTextOutside env none b
  | .list t [.call "$keyword value" es] =>
    if namesOptional t then Expr.listTypedOutside sc env es else some (outsideKeyword "value")
  | .list _ es | .listInit _ es =>
    Expr.listTypedOutside sc env es
  | .withDrops e _ _ _ | .temp _ e => Expr.typedOutside sc env e

/-- Walk the expressions and their matching parameters in source order. -/
def Expr.listTypedOutside (sc : TypedScope) (env : TyEnv) (es : List Expr)
    (params : List Param := []) : Option String :=
  match es with
  | [] => none
  | e :: es => Expr.typedOutside sc env e <|> sc.foreignTextOutside env params.head? e <|>
      Expr.listTypedOutside sc env es params.tail
end

end MojoGrimoire.Parse
