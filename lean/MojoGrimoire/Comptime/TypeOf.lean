import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Comptime.LiteralType
import MojoGrimoire.Check.Instantiate

/-!
The type of an expression, `type_of(e)` (#1946).

A type is named by its text, `type_of(x + 1)`, until the pass comes to it.
Then it is the type that `e` has where the text stands. `e` never runs, and is
no use of what it names, so nothing of it is left in the program; but it is
checked as if it stood there. So the pass that checks every declaration also
checks a function that takes the variables of `e` as arguments and holds `e`
alone, and an error of it is one of the statement around
(`tests/sweep/type-of/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The expressions in the parentheses of the text `x` of a `type_of(…)`. -/
def typeOfOperands (x : Name) : Option (List Expr) := do
  let toks ← (lex x).toOption
  let n := 10 * toks.length + 100
  let (es, _) ← ((typeOfArgs (expr n) (annotation n) n).run { toks := toks.drop 2, lines := [], bodies := [] }).toOption
  pure es

/-- The result of a function or a method whose signature asks for the type of an expression and is not
read yet. -/
def unreadResult : Ty := .struct "$unread"

/-- Whether a type in the signature of `fd` asks for that of an expression. -/
def asksInSignature (fd : FunDecl) : Bool :=
  let types := fd.result :: (if fd.raises matches .none then [] else [fd.raises.type]) ++ fd.params.map (·.ty)
  types.any fun t => asksForType (.list t [])

/-- The function `fd` before its signature is read, if that asks for the type of an expression. -/
def unreadSignature (fd : FunDecl) : FunDecl := { fd with params := [], result := unreadResult, raises := .none, body := stubBody }

/-- The functions of `fds` whose signatures are read, with those of all others of their names. A call
chooses among them all. -/
def readOnly (fds : List FunDecl) : List FunDecl :=
  let unread := (fds.filter (·.result == unreadResult)).map (·.name)
  if unread.isEmpty then fds else fds.filter (!unread.contains ·.name)

/-- The error `why` of an expression, unless it is that a declaration is missing which is there, but whose
signature is not read yet: the two need one another then. -/
def unreadError (why : CheckError) : M CheckError := do
  let st ← get
  unless st.checking do return why
  let has (p : Program) (s m : Name) := (findStruct p s).any fun sd => (readOnly sd.methods).any (·.name == m)
  let method (s m : Name) : Bool := !has st.out s m && (has st.source s m ||
    (findStruct st.out s).any (·.methods.any (·.name == m)))
  pure (match why with
    | .notAList (.struct s) => if method s "__getitem__" then .recursiveStruct s else why
    | .unknownAttribute s m | .missingMethod (.struct s) m => if method s m then .recursiveStruct s else why
    | .unknownVariable f => if st.out.funs.any fun fd => fd.name == f && fd.result == unreadResult then .recursiveStruct f else why
    | _ => why)

/-- Reads the signatures that ask for the type of an expression, each by one of `rest`. One whose
expression has an error waits for the others, since it may use what one of these declares. Once none can go on without
an error, those with an error of their own keep it, and the rest need one another. -/
def readAsking : Nat → List (M Unit) → M Unit
  | 0, _ => pure ()
  | n + 1, rest => do
    let mut waiting : List (M Unit × Bool) := []
    for read in rest do
      let st ← get
      match read.run st with
      | .error _ => waiting := waiting ++ [(read, false)]
      | .ok ((), after) =>
        let errors := (after.marks.take (after.marks.length - st.marks.length)).map (·.2)
        if errors.isEmpty then set after
        else waiting := waiting ++ [(read, !errors.any (· matches .recursiveStruct _))]
    if waiting.length < rest.length then return ← readAsking n (waiting.map (·.1))
    let (own, others) := waiting.partition (·.2)
    for (read, _) in own do read
    if own.isEmpty then for (read, _) in others do read
    else readAsking n (others.map (·.1))

/-- The first error of the expression `e` where the scope `sc` ends: that of a
function with nothing else in it, whose arguments are the variables that `e`
names. They are values that it may take, but for a parameter that the function
around only reads. -/
def errorOf (sc : Scope) (e : Expr) : M (Option CheckError) := do
  let variables := (sc.names.filter (·.2.isVariable)).map (·.1)
  let xs := (variables.filter (Expr.names · e)).eraseDups
  -- The types of these may name the places of others, which come first.
  let origins ← xs.flatMapM fun x => do
    pure (((← typeOf sc (.place (.var x))).elim [] originParts).map (·.root))
  let ps ← ((variables.filter fun x => origins.contains x && !xs.contains x).eraseDups ++ xs).mapM fun x => do
    let conv := match sc.within.params.find? (·.name == x) with
      | some p => if p.conv == .read then Conv.read else .owned
      | none => .owned
    pure (⟨conv, x, (← typeOf sc (.place (.var x))).getD .unknown⟩ : Param)
  let out := (← get).out
  let bare (fd : FunDecl) : FunDecl := { fd with body := stubBody }
  let funs := (readOnly out.funs).map bare
  -- The type of a field may not be read yet.
  let isRead (t : Ty) := !(Ty.structNames t).any isTypeOf
  let fd : FunDecl := { name := askedVariable, params := ps, result := .noneType, body := [.discard e], raises := true }
  let prog : Program := { out with
    funs := funs ++ [fd]
    structs := out.structs.map fun sd => if sd.trait then sd else
      { sd with fields := sd.fields.filter (isRead ·.2)
                init := sd.init.map bare, methods := (readOnly sd.methods).map bare, replacedInits := sd.replacedInits.map bare
                deinit := sd.deinit.map fun _ => stubBody }
    order := [.func funs.length] }
  let rec first (prog : Program) : Nat → Option CheckError
    | 0 => none
    | n + 1 =>
      let terms := inferRaw prog
      let check : Except Rejection Unit := do checkFlow terms false (← checkTypes terms false)
      match check with
      | .error r =>
        if r.decl == askedVariable then some r.error
        -- A struct that is not read in full yet has no error of its own, and hides none of `e`.
        else if prog.structs.any (·.name == r.decl) then
          first { prog with structs := prog.structs.map fun sd => if sd.name == r.decl then { sd with fields := [], methods := [] } else sd } n
        else none
      | .ok _ => none
  (first prog 4).mapM unreadError

/-- The method that the place `p` names without calling it, if it is one of a
struct of the program. -/
def boundMethod? (sc : Scope) (p : Place) : M (Option Name) := do
  let .field q m := p | pure none
  let some (.struct s) ← typeOf sc (.place q) | pure none
  let some sd := findStruct (← get).out s | pure none
  let method := sd.methods.any (·.name == m) || (← get).uncalled.any fun (y, n, _) => y == s && n == m
  pure (if method && (sd.fields.lookup m).isNone then some m else none)

/-- The literal type of the place `p`, when it is a field of one
(`storedField`). -/
def literalPlace? (sc : Scope) (p : Place) : M (Option Ty) := do
  let fields := (← get).literals
  let .field q f := p | pure none
  if fields.isEmpty then return none
  let some (.struct x) ← typeOf sc (.place q) | pure none
  pure (fields.lookup (x, f))

/-- The type of the standard output, error output or input that `x` names in the
source, a value that a function of the library makes at each use (#1821). -/
def outputTy? (x : Name) : M (Option Ty) := do
  let t := Ty.struct (appliedName "BorrowedFileDescriptor" [])
  pure (((findFun (← get).source ("$" ++ x)).map (·.result)).filter (· == t))

/-- The type of the function that the name `g` alone stands for in the scope `sc`: one of
the program, or of the library that is declared once. One that is declared several
times has no type. -/
def namedFunction? (sc : Scope) (g : Name) : M (Option Ty) := do
  if (sc.names.lookup g).isSome then return none
  let p := (← get).source
  match p.funs.filter (·.name == g) with
  | [_] => pure (some (functionType g))
  | _ :: _ => pure none
  | [] => match libraryHandle? p g [] with
    | some (.ok _) => pure (some (functionType g))
    | some (.error why) => reject sc why
    | none => pure none

/-- The type that the expression `e` has where the scope `sc` ends, if it is known.
An error of `e` is one there. -/
def typeOfValue? (r : Reader) (sc : Scope) (e : Expr) : M (Option Ty) := do
  let sc := { sc with static := false }
  if let .place (.var g) := e then
    if hasTypeOfNone sc e then return some typeOfNone
    if let some t ← namedFunction? sc g then return some t
  match ← typeOrTraits? r sc e with
  | some (.type t) => return some (← unknownType s!"AnyStruct[{Print.tyText t}]")
  | some (.traits ks) => return some (← unknownType s!"AnyTrait[{" & ".intercalate ks}]")
  | _ => pure ()
  let e ← r.expr sc e
  if let some m := markIn? [e] then
    if let .call m _ := m then if let some why := (← get).marks.lookup m then reject sc why
  if let some t := literalType? e then return some t
  if let .place (.var g) := e then
    if sc.texts.contains g then return some (.struct "StaticString")
    if (sc.names.lookup g).isNone && (findFun (← get).out g).isSome then return some (functionType g)
  if let .place p := e then
    if let some m ← boundMethod? sc p then reject sc (.unsupportedBoundMethod m)
    if let some t ← literalPlace? sc p then return some t
  if (← get).checking && !(e matches .place (.var _)) then
    if let some why ← errorOf sc e then reject sc why
  match ← typeOf sc e with
  | some t =>
    -- The type of a view of a text, or of a list of them, names the origin.
    let held ← if t == textSpan || t == .list textSpan then typeOf sc (heldView e) else pure none
    pure (some (settledTy (held.getD t)))
  | none =>
    if let .place (.var g) := e then if let some t ← outputTy? g then return some t
    if let some why ← errorOf sc e then reject sc why
    pure none

/-- The type `t` of the expression `e`, with the origin of `e` in it when it is a view: that which a tuple of
`e` keeps. -/
def viewWithOrigin (sc : Scope) (e : Expr) (t : Ty) : M Ty := do
  unless t matches .listIter _ (.view _) do return t
  let some held ← typeOf { sc with static := false } (.call tupleCall [e]) | return t
  pure (match tupleParts? (← get).out held with
    | some [u] => u
    | _ => t)

/-- The type that the text `x`, `type_of(e)`, names in the scope `sc`. -/
def typeOfMeaning (r : Reader) (sc : Scope) (x : Name) : M Meaning := do
  -- A module has a type that is none for a variable.
  if x.contains '$' && x.startsWith (typeOfWord ++ "(" ++ moduleValueName "") then return .value (.str x) .unknown
  let some es := typeOfOperands x | outside "`type_of` of an expression that cannot be read"
  let [e] := es | reject sc (.arityMismatch typeOfWord 1 es.length)
  match ← typeOfValue? r sc e with
  | some t => .type <$> viewWithOrigin sc e t
  | none => outside "`type_of` of an expression whose type is not known"

/-- The type of the place `p`, whose members may be known at compile time. That of
an argument of the declaration around `sc` may name parameters. -/
def placeTy (r : Reader) (sc : Scope) (p : Place) : M (Option Ty) := do
  -- A type of the library whose arguments are not read yet is `$indexType`.
  let isRead (t : Ty) (st : State) : Bool := ![hiddenTy "$indexType", hiddenTy "$indexBound"].contains t && (Ty.structNames t).all fun s =>
    (findStruct st.out s).isSome || match nameParts s with
      | none => !isOpened s && !isTypeOf s
      | some (h, _) => (parametersOf st.source h).params.isEmpty || s.startsWith "SIMD[DType." || appliesKnown st s
  if let some t ← typeOf sc (.place (← r.place { sc with static := false } p)) then
    if isRead t (← get) then return some t
  let .var x := p | return none
  (sc.within.params.find? (·.name == x)).mapM fun a => r.ty { sc with static := true } a.ty

/-- The list of the types of the fields that the call `e` gives, if it is
`reflect[T].field_types()`. -/
def fieldTypes? (r : Reader) (sc : Scope) (e : Expr) : M (Option Meaning) := do
  let .method p "field_types" [] := e | pure none
  match ← r.known sc p with
  | some (.handle t) => pure (some (.fieldTypes t))
  | _ => pure none

end MojoGrimoire.Comptime
