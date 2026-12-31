import MojoGrimoire.Comptime.Bind
import MojoGrimoire.Comptime.FunctionTraits
import MojoGrimoire.Comptime.Match
import MojoGrimoire.Comptime.Opened

/-!
Function types with parameters in brackets or a `where` (#2504): `def[n: Int](Int) -> Int` is a
trait with a method `__call__` that has these parameters, and a `thin` one the type of a parameter
in brackets (`tests/sweep/lambda-forms-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The parameters `ps` with those that an open type of an argument stands for, `Some[K]`, after the
written ones. -/
def writtenFirst (ps : List CtParam) : List CtParam :=
  let (hidden, written) := ps.partition (isOpened ·.name)
  written ++ hidden

/-- What the function type with the text `k` says: its signature in brackets, whether it is `thin`,
and the rest as a type. A parameter with no name has one that no argument can name. -/
def openFunction? (k : Name) : Option (CtSig × Bool × Ty) := do
  guard (isOpenFunction k)
  let toks ← (lex k).toOption
  let n := 10 * toks.length + 100
  let read : P (CtSig × Bool × Ty) := do
    let _ ← acceptKw "def"
    let (ps, claims, thin, t) ← functionParts (expr n) (collectionArgument (arith n [addOps, mulOps])) 0 n
    let params := (markInferred (ps.getD [])).zipIdx.map fun (p, i) => if p.name == "" then { p with name := s!"$p{i}" } else p
    pure ({ params, claims }, thin, t)
  let ((sig, thin, t), _) ← (read.run (textState k toks)).toOption
  some (sig, thin, Ty.substStructs [("Never", neverType)] t)

/-- The names that the function type with the text `k` uses, whose parameters in brackets are `own`:
no name of a parameter where it is declared, no word for an effect, and nothing that a text in it says. -/
def usedNames (k : Name) (own : List Name) : List Name :=
  let toks := ((lex k).toOption.getD []).map (·.tok)
  ((toks.zip (toks.drop 1 ++ [.newline])).filterMap fun
    | (.ident _, .sym ":") => none
    | (.ident x, _) => if ["def", "thin", "raises", "abi", "where", "else"].contains x || own.contains x then none else some x
    | _ => none).eraseDups

/-- What stands between the text of a function type and the names around it that it uses, in its
name (`openType`). The text of a program's own type has no line break. -/
def aroundMark : String := "\nwith "

/-- The text of the function type with the name `k` (`openType`). -/
def writtenOpen (k : Name) : Name := (k.splitOn aroundMark).headD k

/-- Rejects the traits `ks` where a type is needed. A name in a function type among them that nothing
declares is the first error. -/
def rejectTraits {α : Type} (sc : Scope) (ks : List Name) : M α := do
  for k in ks do
    let (own, t) := ((openFunction? k).map fun (sig, _, t) => (sig.params.map (·.name), t)).getD ([], (traitType? k).getD .unknown)
    for x in Ty.structNames t do
      if !own.contains x && (sc.names.lookup x).isNone then
        if let some x := unknownIn (← get) (.struct x) then reject sc (.unknownVariable x)
  reject sc typeArgumentMismatch

/-- Whether the program `p` names a function type with parameters. -/
def namesOpenFunctions (p : Program) : Bool :=
  let named (k : Name) : Bool := (k.splitOn "def[").length > 1
  (p.signatures.any fun (_, sig) => sig.params.any fun q => q.bounds.any named || (Ty.structNames q.ty).any named) ||
    (p.generics.any fun (_, ts) => ts.any (·.2.any named)) || p.constants.any fun c => c.bounds.any named || match c.value with
      | some (.call "$type" [.list t []]) => (Ty.structNames t).any named
      | some (.place (.var k)) => named k
      | _ => false

/-- The parameters of a function type as those of a function, without what a call sees of them. -/
def typeParams (t : Ty) : List Param :=
  match t with
  | .fn ps .. => ps.toList.zipIdx.map fun ((x, c, t), i) => ⟨c, traitParam i (typeFormal x), t⟩
  | _ => []

/-- The function that the function type `t` describes, with the name `f` and a stub for its body, and
its default values. -/
def describedBy (f : Name) (t : Ty) : FunDecl × List (Name × Expr) :=
  match t with
  | .fn ps r _ =>
    let places := referenceResult? r
    ({ name := f, params := typeParams t, result := (places.map (·.2)).getD r, body := stubBody
       origin := places.map (·.1), raises := .ofFnTy t },
     ps.formals.zipIdx.filterMap fun (p, i) => p.default.map (traitParam i p, ·))
  | _ => ({ name := f, params := [], result := t, body := stubBody }, [])

/-- The name in the program of the function type with the text `k` in the scope `sc`. The names
around it that it uses are a part of it. One that is a trait is declared as one, whose method has
the signature in brackets. -/
def openType (_r : Reader) (sc : Scope) (k : Name) : M Name := do
  let st ← get
  let known? := st.openTypes.lookup k
  if known?.isSome && writtenOpen k != k then return k
  let own := ((known?.map (·.1)) <|> (openFunction? k).map (·.1)).elim [] (·.params.map (·.name))
  let used := usedNames k own
  let around := sc.names.filter fun (x, m) => !m.isVariable && used.contains x
  -- One that was read where a name around it had no value yet is another one here.
  if known?.isSome && around.isEmpty then return k
  let some (sig, thin, t) := openFunction? k | outside s!"the function type `{k}`"
  if !thin && !sig.claims.isEmpty then reject sc (.typeMismatch (.struct k) .unknown)
  -- A claim of the type is about its brackets.
  if let .fn ps .. := t then if let some p := ps.formals.find? fun p => p.name != "" && sig.claims.any (Expr.names p.name) then
    reject sc (.valueAsType p.name)
  if (sig.params.countP (·.name.startsWith "$p")) > 1 then reject sc (.duplicate "")
  -- A parameter with no name is given by position only, so it stands alone or before a `/`.
  if sig.params.length > 1 then if let some p := sig.params.find? fun p => p.name.startsWith "$p" && p.kind != .positional then
    reject sc (.invalidParameter p.name)
  let around := around.foldl (fun acc (x, m) => if acc.any (·.1 == x) then acc else acc ++ [(x, m)]) []
  let key := if around.isEmpty then k else
    s!"{k}{aroundMark}{", ".intercalate (around.map fun (x, m) => s!"{x} = {meaningText st.table m}")}"
  if (st.openTypes.lookup key).isSome then return key
  let (fd, defaults) := describedBy "__call__" t
  let (fd, sig) := openedParams st.source none fd sig
  let sig := { sig with params := writtenFirst sig.params }
  let t : Ty := match t with
    | .fn ps r e =>
      let qs := FnParams.ofList ((ps.toList.zip fd.params).map fun ((x, c, _), p) => (x, c, p.ty))
      .fn (ps.raised.elim qs (qs.raising ·)) r e
    | t => t
  modify fun st => { st with openTypes := (key, sig, thin, t, around) :: st.openTypes }
  if thin then return key
  let call := { fd with params := ⟨.read, "self", .struct key⟩ :: fd.params }
  let sd : StructDecl :=
    { name := key, fields := [], copying := .none, fieldwiseInit := false, init := none, deinit := none
      methods := [call], conformances := ["Movable", "Deinitable"], trait := true, required := ["__call__"] }
  let m := traitMarkers t
  let method := key ++ ".__call__"
  modify fun st =>
    let i := st.out.structs.length
    { st with
      envs := (key, { names := around }) :: st.envs
      source := Program.indexed { st.source with
        structs := st.source.structs ++ [sd]
        signatures := (method, sig) :: st.source.signatures
        defaults := if defaults.isEmpty then st.source.defaults else st.source.defaults ++ [(method, defaults)]
        markers := if m == {} then st.source.markers else st.source.markers ++ [(method, m)] }
      out := { st.out with
        structs := st.out.structs ++ [{ sd with methods := [], required := [] }]
        order := if st.checking then st.out.order ++ [.struct i []] else st.out.order } }
  pure key

/-- The function named `f` that stands for a value of the type `k`, a `thin` function type with
parameters, of which nothing else is known: what its type says, with a stub for its body. -/
def declareTyped (f k : Name) : M Meaning := do
  let some (sig, _, t, names) := (← get).openTypes.lookup k | return .type (.struct k)
  let (fd, defaults) := describedBy f t
  let m := traitMarkers t
  let m := { m with slash := m.slash.map (· - 1), star := m.star.map (· - 1) }
  modify fun st => { st with
    typedFuns := f :: st.typedFuns, envs := (f, { names }) :: st.envs
    source := Program.indexed { st.source with
      funs := st.source.funs ++ [fd]
      signatures := (f, sig) :: st.source.signatures
      defaults := if defaults.isEmpty then st.source.defaults else st.source.defaults ++ [(f, defaults)]
      markers := if m == {} then st.source.markers else st.source.markers ++ [(f, m)] } }
  pure (.family f [] [])

/-- The name of the trait `k`, with what its types stand for in the scope `sc`
when it is a function type. The program then has the trait. -/
def readTrait (r : Reader) (sc : Scope) (k : Name) : M Name := do
  if isOpenFunction k || ((← get).openTypes.lookup k).isSome then return ← openType r sc k
  let some t := traitType? k | pure k
  let t ← r.ty { sc with static := true } t
  let sd := traitOf t
  let out := (← get).out
  unless out.structs.any (·.name == sd.name) do
    let i := out.structs.length
    let m := traitMarkers t
    modify fun st => { st with out := { st.out with
      structs := st.out.structs ++ [sd]
      markers := if m == {} then st.out.markers else st.out.markers ++ [(sd.name ++ ".__call__", m)]
      order := if st.checking then st.out.order ++ [.struct i [.method 0]] else st.out.order } }
  pure sd.name

end MojoGrimoire.Comptime
