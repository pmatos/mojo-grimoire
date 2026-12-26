import MojoGrimoire.Comptime.FunctionNames
import MojoGrimoire.Comptime.Inferred
import MojoGrimoire.Comptime.Questions
import MojoGrimoire.Comptime.LiteralType
import MojoGrimoire.Core.TypeLayout

/-!
What a program asks of a type with `reflect[T]` (#1946).

`reflect[T]` is a type whose members answer questions about `T` with constants,
so nothing of it is left in the program that runs: a name is a string literal,
a number of fields a number, and the type of a field that type. A reference to
a field, `field_ref[i](x)`, is a call of a function of the program that takes
`x` and returns a reference to its field, so it borrows the whole of `x`.

In a body that is checked for all values of its parameters the fields of a type
parameter are unknown: their number is an unknown value, and the type of a
field one of which nothing is known (`tests/sweep/reflection/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The name of the function that gives the handle of a type. -/
def reflectWord : Name := "reflect"

/-- How many fields a type of the library has. -/
def libraryFieldCount : Ty → Option Nat
  | .num _ | .bool | .noneType | .array .. => some 1
  | .string => some 3
  | .list _ => some 2
  | t@(.struct s) => match writtenTy t with
    | .fn _ r _ => if (appliedGeneric? r).any ["Optional", "Tuple"].contains then some 1 else none
    | _ => if s == "Error" then some 2 else if s == noneTypeName then some 1 else none
  | .fn _ r _ => if (appliedGeneric? r).any ["Optional", "Tuple"].contains then some 1 else none
  | _ => none

/-- Whether the struct `s` stands for a type with cases, which holds them in one
field of its own. -/
def holdsCases (s : Name) : M Bool := do pure ((← get).out.cases.any (·.name == s))

/-- The fields of the type `t`: of a struct of the program, or nothing where
only their number is known, as of a type with cases, or nothing is, of a type
parameter. -/
def fieldsOf (sc : Scope) (t : Ty) : M (Option (List (Name × Ty))) := do
  let .struct s := t | pure none
  let out := (← get).out
  if isAppliedName s || (← holdsCases s) then return none
  let some sd := findStruct out s | pure none
  if sd.archetype || sd.trait then return none
  if sd.fields.isEmpty then
    -- A struct whose fields are being read asks for its own.
    if let some (s, _) := (← get).structs.lookup (heldStruct s) then
      if (← sourceStruct? s).any (!·.fields.isEmpty) then reject sc (.recursiveStruct s)
  pure (some sd.fields)

/-- Whether nothing is known of the fields of the type `t`: it is that of a type
parameter. -/
def isUnknownType (t : Ty) : M Bool := do
  let out := (← get).out
  pure (match t with
    | .struct s => isArchetype out s
    | _ => false)

/-- An `Int` constant. -/
def intConstant (n : Nat) : Expr := .num (.ofInt (.int .int) n)

/-- What `reflect[t].field_count()` is. -/
def fieldCount (sc : Scope) (t : Ty) : M Expr := do
  if let some fs ← fieldsOf sc t then return intConstant fs.length
  if let some n := libraryFieldCount t then return intConstant n
  if let .struct s := t then
    if ← holdsCases s then return intConstant 1
  if ← isUnknownType t then return ← symbolFor (.atom .int s!"fields of {Print.tyText t}") .int
  outside "the fields of a type of the library"

/-- The constant `i` of an index: its value, if it is known, and its text. -/
def constantIndex (r : Reader) (sc : Scope) (i : Expr) : M (Option Int × String) := do
  match ← r.meaning { sc with static := true } .int i with
  | .value (.str _) _ => reject sc (.typeMismatch .int .string)
  | .value e _ => pure ((plainNorm e).int?, (norm (← get).table false e).key)
  | _ => reject sc (.typeMismatch .int .unknown)

/-- The name and the type of the field at the index `i` of the type `t`. The
type is unknown where the index is, or where there is no such field. -/
def fieldAt (r : Reader) (sc : Scope) (t : Ty) (i : Expr) : M (Option Name × Ty) := do
  let (k, key) ← constantIndex r sc i
  let fs ← fieldsOf sc t
  if fs.isNone && !(← isUnknownType t) then outside "the fields of a type of the library"
  let known := do
    let k ← k
    guard (k ≥ 0)
    (← fs)[k.toNat]?
  match known with
  | some (f, u) => pure (some f, u)
  | none => pure (none, ← unknownType s!"field {key} of {Print.tyText t}")

/-- The type of the field at the index `i` of the type `t`, where there must be
one: a program that reaches this for none is not instantiated. -/
def fieldTypeAt (r : Reader) (sc : Scope) (t : Ty) (i : Expr) : M Ty := do
  let (f, u) ← fieldAt r sc t i
  if f.isNone && ((← constantIndex r sc i).1.isSome || !(← get).checking) && !(← isUnknownType t) then
    reject sc .failedEvaluation
  pure u

/-- The text of the constant string `e`. -/
def constantText (r : Reader) (sc : Scope) (e : Expr) : M String := do
  match ← r.meaning { sc with static := true } .unknown e with
  | .value e _ => match literalText? e with
    | some s => pure s
    | none => outside "a name of a field that is no literal"
  | _ => reject sc (.typeMismatch .string .unknown)

/-- The index of the field named `f` of the type `t`; nothing for a type
parameter. -/
def fieldNamed (sc : Scope) (t : Ty) (f : Name) : M (Option (Option Nat)) := do
  match ← fieldsOf sc t with
  | some fs => pure (some (fs.findIdx? (·.1 == f)))
  | none => if ← isUnknownType t then pure none else outside "the fields of a type of the library"

/-- The type of the field named `f` of the type `t`. -/
def fieldTypeNamed (sc : Scope) (t : Ty) (f : Name) : M Ty := do
  let unknown := unknownType s!"field {f} of {Print.tyText t}"
  match ← fieldNamed sc t f with
  | some (some k) => pure ((((← fieldsOf sc t).getD [])[k]?).elim .unknown (·.2))
  | _ => unknown

/-- The full name of the type `t`. That of one function, or of `None`, has no name of its own. -/
def fullName (prog : Program) (t : Ty) : Option String :=
  if isFunctionType t || t == .noneType then some "std.builtin._stubs.__MLIRType[<unprintable>]" else
  let (prog, t) := withLibraryTypes prog t
  typeText (structText prog 64) 2 t

/-- The name `s` of a type without its module and its parameters. -/
def baseOfName (s : String) : String :=
  let head := (s.splitOn "[").headD ""
  ((head.splitOn ".").getLast?).getD head

/-- The name `s` with the modules of the types that stand without theirs. -/
def qualifiedName (s : String) : String :=
  let paths := [("SIMD", "std.simd."), ("DType", "std.builtin.dtype."), ("String", "std.collections.string.string."),
    ("Bool", "std.builtin.bool."), ("List", "std.collections.list.")]
  let flush (word : List Char) (before : Option Char) : List Char :=
    let w := String.ofList word.reverse
    (if before == some '.' then "" else (paths.lookup w).getD "").toList ++ word.reverse
  let rec go (out word : List Char) (before : Option Char) : List Char → List Char
    | [] => out ++ flush word before
    | c :: cs =>
      if c.isAlphanum || c == '_' then go out (c :: word) before cs
      else go (out ++ flush word before ++ [c]) [] (some c) cs
  String.ofList (go [] [] none s.toList)

/-- The text `s`, which answers the question `what`. It is a constant, but not
one that is known before the program runs. -/
def answerText (s : Option String) (what : String) : M Expr := do
  if (← get).checking then return ← symbolFor (.other what) staticText
  let some s := s | outside "the name of this type"
  pure (.str s)

/-- The function of the program that gives a reference to the field at the index
`i` of a value of the type `t`. -/
def fieldGetter (r : Reader) (sc : Scope) (t : Ty) (i : Expr) : M Name := do
  let (f, u) ← fieldAt r sc t i
  let key := s!"reference to {f.getD (Print.tyText u)} of {Print.tyText t}"
  let st ← get
  if let some g := st.instances.lookup key then return g
  let g := s!"field_ref__v{st.instances.length}"
  let body : List Stmt := f.elim stubBody fun f => [.ret (some (.place (.field (.var "x") f)))]
  let fd : FunDecl := { name := g, params := [⟨.ref, "x", t⟩], result := u, body, origin := some ["x"] }
  set { st with instances := (key, g) :: st.instances, out := { st.out with funs := st.out.funs ++ [fd] } }
  pure g

/-- `rebind[t](e)`: `e` itself, whose type must be `t` where a run reaches this.
In a body that is checked for all values of its parameters the types may
differ. -/
def rebound (sc : Scope) (t : Ty) (e : Expr) : M Expr := do
  let some u ← typeOf sc e | outside "`rebind` of a value whose type is not known"
  let u := settledTy u
  let st ← get
  if t != u && !st.checking then reject sc .failedEvaluation
  let key := s!"rebind {Print.tyText u} as {Print.tyText t}"
  if let some g := st.instances.lookup key then return .call g [e]
  let g := s!"rebind__v{st.instances.length}"
  let body : List Stmt := if t == u then [.ret (some (.place (.var "x")))] else stubBody
  let fd : FunDecl := { name := g, params := [⟨.ref, "x", u⟩], result := t, body, origin := some ["x"] }
  set { st with instances := (key, g) :: st.instances, out := { st.out with funs := st.out.funs ++ [fd] } }
  pure (.call g [e])

/-- What the call `reflect[t].m[brackets](args)` is, or that of the handle of a
function (`askFunction`). -/
def ask (r : Reader) (sc : Scope) (t : Ty) (m : Name) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  if let some g := handledFunction? t then return ← askFunction sc g m brackets args
  let out := (← get).out
  let text := Print.tyText t
  let plain (e : M Expr) : M Expr :=
    if !brackets.isEmpty || !args.isEmpty then reject sc (.arityMismatch m 0 (brackets.length + args.length)) else e
  match m, brackets with
  | "name", [(some "qualified_builtins", .bool b)] =>
    answerText ((fullName out t).map fun s => if b then qualifiedName s else s) s!"name of {text} {b}"
  | "name", _ => plain (answerText (fullName out t) s!"name of {text}")
  | "base_name", _ => plain (answerText ((fullName out t).map baseOfName) s!"base name of {text}")
  | "is_struct", _ => plain do
    if (← get).checking then symbolFor (.other s!"{text} is a struct") .bool else pure (.bool true)
  | "field_count", _ => plain (fieldCount sc t)
  -- No program of the subset declares any.
  | "annotations", _ => plain (pure (.call tupleCall []))
  | "field_names", _ => plain do
    match ← fieldsOf sc t with
    | some fs => pure (.list (.array staticText fs.length) (fs.map fun (f, _) => .str f))
    | none =>
      let n ← sizeOf (← fieldCount sc t)
      symbolFor (.other s!"field names of {text}") (.array staticText n)
  | "field_index", [(none, e)] =>
    let f ← constantText r sc e
    match ← fieldNamed sc t f with
    | some (some k) => pure (intConstant k)
    | some none => reject sc .failedEvaluation
    | none => symbolFor (.atom .int s!"index of {f} in {text}") .int
  | "field_offset", [(some x, e)] => do
    let k ← match x with
      | "name" => fieldNamed sc t (← constantText r sc e)
      | "index" => do
        let (k, _) ← constantIndex r sc e
        let n := ((← fieldsOf sc t).getD []).length
        pure (k.map fun k => if k ≥ 0 && k.toNat < n then some k.toNat else none)
      | _ => reject sc (.unexpectedKeyword x)
    let unknown := symbolFor (.atom .int s!"offset {x} {Print.exprText 0 e} in {text}") .int
    if ← isUnknownType t then return ← unknown
    match k with
    | some (some k) =>
      let start := do
        let .struct s := t | none
        let sd ← findStruct out s
        fieldStart (structLayouts out.structs) sd (← sd.fields[k]?).1
      let some n := start | outside "the size of a field"
      pure (intConstant n)
    | some none => reject sc .failedEvaluation
    | none => unknown
  | "field_offset", _ => reject sc (.noMatchingInit (.struct m))
  | "field_ref", [(none, i)] =>
    let [x] := args | reject sc (.arityMismatch m 1 args.length)
    pure (.call (← fieldGetter r sc t i) [x])
  | _, _ => reject sc (.unknownAttribute "Reflected" m)

/-- What the call `reflect[t].field_types().m[brackets](args)` is. -/
def askTypes (r : Reader) (sc : Scope) (t : Ty) (m : Name) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  match m, brackets, args with
  | "all_conforms_to", [(none, k)], [] =>
    let ks ← match ← r.meaning { sc with static := true } .unknown k with
      | .traits ks => pure ks
      | _ => reject sc (.typeMismatch (.struct "AnyTrait") .unknown)
    match ← fieldsOf sc t with
    | some fs =>
      let parts ← fs.mapM fun (_, u) => conforms u ks
      pure (match parts with
        | [] => .bool true
        | p :: ps => ps.foldl (.binary .and) p)
    | none =>
      if ← isUnknownType t then symbolFor (.other s!"all fields of {Print.tyText t} have {" & ".intercalate ks}") .bool
      else outside "the fields of a type of the library"
  | _, _, _ => reject sc (.unknownAttribute "TypeList" m)

/-- Whether `e` is the name of a type that `reflect` gives, a `StaticString`. -/
def isText (r : Reader) (sc : Scope) (e : Expr) : M Bool := do
  match e with
  | .method p m _ => pure ((m == "name" || m == "base_name") && (← r.known sc p) matches some (.handle _))
  | .place (.var x) => pure (sc.texts.contains x)
  | _ => pure false

end MojoGrimoire.Comptime
