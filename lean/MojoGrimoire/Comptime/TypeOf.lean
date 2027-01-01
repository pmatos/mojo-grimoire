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

/-- How the result of a function or a method starts whose signature is not read yet. -/
def unreadMark : Name := "$unread "

/-- The result of the declaration `key` while its signature is not read yet. -/
def unreadResult (key : Name) : Ty := .struct (unreadMark ++ key)

/-- Whether the signature of `fd` is not read yet. -/
def lacksSignature (fd : FunDecl) : Bool := match fd.result with
  | .struct s => s.startsWith unreadMark
  | _ => false

/-- Whether a type in the signature of `fd` asks for that of an expression. -/
def asksInSignature (fd : FunDecl) : Bool :=
  let types := fd.result :: (if fd.raises matches .none then [] else [fd.raises.type]) ++ fd.params.map (·.ty)
  types.any fun t => asksForType (.list t [])

/-- The declaration `key`, `fd`, before its signature is read. -/
def unreadSignature (key : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := [], result := unreadResult key, raises := .none, body := stubBody }

/-- The functions of `fds` whose signatures are read, with those of all others of their names. A call
chooses among them all. -/
def readOnly (fds : List FunDecl) : List FunDecl :=
  let unread := (fds.filter lacksSignature).map (·.name)
  if unread.isEmpty then fds else fds.filter (!unread.contains ·.name)

/-- The error of a use of the function `m`, or the method `m` of the struct `owner`, whose signature is not
read: the one that its signature has, or that the two need one another. -/
def State.unreadUse (st : State) (owner : Option Name) (m : Name) : CheckError :=
  ((st.unread.filter fun u => u.owner == owner && (u.name == m || u.source.name == m)).findSome? (·.why)).getD
    (.recursiveStruct m)

/-- The error `why` of an expression, unless it is that a declaration is missing which is there, but whose
signature is not read yet (`State.unreadUse`). -/
def unreadError (why : CheckError) : M CheckError := do
  let st ← get
  unless st.checking do return why
  let has (p : Program) (s m : Name) := (findStruct p s).any fun sd => (readOnly sd.methods).any (·.name == m)
  let method (s m : Name) : CheckError :=
    if !has st.out s m && (has st.source s m || (findStruct st.out s).any (·.methods.any (·.name == m))) then
      st.unreadUse (some s) m
    else why
  pure (match why with
    | .notAList (.struct s) => method s "__getitem__"
    | .unknownAttribute s m | .missingMethod (.struct s) m => method s m
    | .unknownVariable f => if st.out.funs.any fun fd => fd.name == f && lacksSignature fd then st.unreadUse none f else why
    | _ => why)

/-- The error of a value of the type `t` when that is the result of a declaration whose signature is not
read. -/
def State.unreadType? (st : State) (t : Ty) : Option CheckError := do
  let u ← st.unread.find? (unreadResult ·.key == t)
  pure (st.unreadUse u.owner u.source.name)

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
  let fd : FunDecl := { name := askedVariable, params := ps, result := .noneType, body := withUnseen (← get).unseen [.discard e], raises := true }
  let prog : Program := { out with
    funs := funs ++ [fd]
    structs := out.structs.map fun sd => if sd.trait then sd else
      { sd with fields := sd.fields.filter (isRead ·.2)
                init := sd.init.map bare, methods := (readOnly sd.methods).map bare, replacedInits := sd.replacedInits.map bare
                deinit := sd.deinit.map fun _ => stubBody }
    order := [.func funs.length] }
  let waiting := (← get).unread.filterMap (·.owner)
  let change (names : List Name) (f : StructDecl → StructDecl) (p : Program) : Program :=
    { p with structs := p.structs.map fun sd => if names.contains sd.name then f sd else sd }
  -- The error of `e`, and the structs that an error of their own made poorer first: one that lacks a method
  -- while the signature of that waits keeps only its members, and one whose parameters are not known, nothing.
  let rec first (prog : Program) (poorer : List Name) : Nat → Option (CheckError × List Name)
    | 0 => none
    | n + 1 =>
      let terms := inferRaw prog
      match (do checkFlow terms false (← checkTypes terms false) : Except Rejection Unit) with
      | .ok _ => none
      | .error r =>
        if r.decl == askedVariable then some (r.error, poorer)
        else if poorer.contains r.decl then none
        else if waiting.contains r.decl then first (change waiting ({ · with conformances := [] }) prog) (waiting ++ poorer) n
        else if prog.structs.any (·.name == r.decl) then
          first (change [r.decl] ({ · with fields := [], methods := [] }) prog) (r.decl :: poorer) n
        else none
  let some (found, poorer) := first prog [] 4 | return none
  let why ← unreadError found
  let isOwn := match found with
    | .unknownAttribute s _ | .missingMethod (.struct s) _ | .notAList (.struct s) | .invalidType (.struct s) => !poorer.contains s
    | _ => !poorer.any waiting.contains
  pure (if isOwn || why != found then some why else none)

/-- The error of the value `e` when it is the result of a call of a declaration whose signature is not
read. -/
def unreadValue? (sc : Scope) (e : Expr) : M (Option CheckError) := do
  if (← get).unread.isEmpty then return none
  pure ((← typeOf sc e).bind (← get).unreadType?)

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
  r.needed e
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
