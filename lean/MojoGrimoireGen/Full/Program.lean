import MojoGrimoireGen.Full.Block

/-!
The declarations of the generator over the whole subset (#501): structs,
functions and `main`.

A program draws its features first, then up to three structs, each with
`Int` and `Bool` fields and fields of the structs before it, so that no
struct holds itself. A struct is copied implicitly, explicitly or not at
all, never more freely than its fields; it is `@fieldwise_init` or has an
`__init__` of its own, never both (D-0016); when the program draws
destructors, it has a `__deinit__` that prints, so that when values are
destroyed shows in the output (#502); and it may have getters and
setters. No struct holds a `List`, so none is on a cycle
through one (D-0004, D-0006).

Then up to four functions, each of which may call only the ones before it,
so that the calls are acyclic and every program terminates, under the
native stack limit (#426). A parameter takes each convention: `read`,
`mut`, `var`, and `ref`; a function returns nothing, a value, or its
`ref` parameter, `-> ref [a] Int`, and takes the checksum's accumulator
last, `mut h: Int` (`MojoGrimoireGen.Checksum`). Each body ends by folding
every `Int` and `Bool` that its variables hold into the checksum, printing
it, and its one `return`. Last, `main`, which declares the accumulator
first and ends the same way, so that every value it computes is seen.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- The features of a program: each is on with probability 3 in 4. -/
def genFeatures : G Features := do
  pure { structs := ← chance 3 4, deinits := ← chance 3 4, methods := ← chance 3 4,
         lists := ← chance 3 4, calls := ← chance 3 4, refs := ← chance 3 4,
         transfers := ← chance 3 4, loops := ← chance 3 4 }

/-- The more restrictive of two ways of copying. -/
def meetCopying : Copying → Copying → Copying
  | .none, _ | _, .none => .none
  | .explicit, _ | _, .explicit => .explicit
  | .implicit, .implicit => .implicit

/-- The struct `S{i}`, whose fields may be of the structs of `env`. -/
def genStruct (env : Env) (i : Nat) : G SInfo := do
  let n ← between 1 3
  let fields ← (List.range n).mapM fun j => do
    let structTys := env.structs.map (.struct ·.name)
    let t ← if !structTys.isEmpty && (← chance 1 4) then pick structTys .int
      else pick [.int, .int, .bool] .int
    pure (s!"f{j}", t)
  let wanted ← pick [Copying.none, .explicit, .implicit] .none
  let copying := fields.foldl (fun c (_, t) => meetCopying c (env.copying t)) wanted
  let scalarFields := fields.filter fun (_, t) => t == .int || t == .bool
  let getters ← if env.features.methods then
      scalarFields.filterMapM fun (f, t) => do
        if ← chance 1 2 then pure (some (s!"get_{f}", f, t)) else pure none
    else pure []
  let setters ← if env.features.methods then
      (fields.filter (·.2 == .int)).filterMapM fun (f, _) => do
        if ← chance 1 2 then pure (some (s!"add_{f}", f)) else pure none
    else pure []
  pure { name := s!"S{i}", fields, copying, fieldwise := ← chance 2 3,
         deinit := env.features.deinits, getters, setters }

/-- The declaration of a struct. -/
def SInfo.decl (si : SInfo) : StructDecl :=
  let self : Param := ⟨.read, "self", .struct si.name⟩
  let init : Option FunDecl := if si.fieldwise then none else
    let params := si.fields.map fun (f, t) => match t with
      | .struct _ => Param.mk .owned s!"a_{f}" t
      | _ => Param.mk .read s!"a_{f}" t
    let body := si.fields.map fun (f, t) => match t with
      | .struct _ => Stmt.assign (.field (.var "self") f) (.transfer (.var s!"a_{f}"))
      | _ => Stmt.assign (.field (.var "self") f) (.place (.var s!"a_{f}"))
    some ⟨"__init__", ⟨.out, "self", .struct si.name⟩ :: params, .noneType, body, none⟩
  let shown := (si.fields.filter fun (_, t) => t == .int || t == .bool).map fun (f, _) =>
    Expr.place (.field (.var "self") f)
  let deinit := if si.deinit then some [Stmt.print (.str s!"~{si.name}" :: shown)] else none
  let getters := si.getters.map fun (m, f, t) =>
    FunDecl.mk m [self] t [.ret (some (.place (.field (.var "self") f)))] none
  let setters := si.setters.map fun (m, f) =>
    FunDecl.mk m [{ self with conv := .mutable }, ⟨.read, "d", .int⟩] .noneType
      [.assign (.field (.var "self") f)
        (.binary .add (.place (.field (.var "self") f)) (.place (.var "d")))] none
  let conformances := match si.copying with
    | .none => []
    | .explicit => ["Copyable"]
    | .implicit => ["ImplicitlyCopyable"]
  { name := si.name, fields := si.fields, copying := si.copying, fieldwiseInit := si.fieldwise,
    init, deinit, methods := getters ++ setters, conformances }

/-- A parameter of a function, named `p{j}`. `ref` and `mut` take a struct
or a list, whose place the caller passes; `read` and `var` any type. -/
def genParam (env : Env) (j : Nat) : G Param := do
  let t ← pick (varTypes env) .int
  let byPlace := match t with | .struct _ | .list _ => true | _ => false
  let conv ← if byPlace then pick [Conv.read, .read, .mutable, .owned, .ref] .read
    else pick [Conv.read, .read, .owned] .read
  pure ⟨conv, s!"p{j}", t⟩

/-- The variable that a parameter is inside its function. -/
def paramVar (p : Param) : Var :=
  match p.conv with
  | .read | .ref => { name := p.name, ty := p.ty, mutable := false, pinned := true }
  | .mutable => { name := p.name, ty := p.ty, pinned := true }
  | _ => { name := p.name, ty := p.ty }

/-- The folds into the checksum that end a function: of every `Int` and
`Bool` that a variable holds, itself or in its fields. -/
def foldAll (env : Env) (sh : Shape) : GC (List Stmt) := do
  newStatement
  let c ← get
  pure (c.vars.reverse.flatMap fun v =>
    if readable c v then
      (paths env v).flatMap fun (p, t) =>
        if t == .int || t == .bool then fold sh.verbose (.place p) t else []
    else [])

/-- The function `f{i}` of the shape `sh`, which may call the functions of
`env`. -/
def genFunction (env : Env) (sh : Shape) (i : Nat) : G (FunDecl × FInfo) := do
  -- A function that returns a reference takes its origin first, as
  -- `ref p0: Int`, and returns it: a reference into a field of a `ref`
  -- parameter does not escape a function that is not a method.
  let returnsRef ← if env.features.refs then chance 1 4 else pure false
  let n ← below 4
  let others ← (List.range n).mapM fun j => genParam env (j + if returnsRef then 1 else 0)
  let own := if returnsRef then ⟨.ref, "p0", .int⟩ :: others else others
  let params := own ++ [accParam]
  let refResult : Option Name := if returnsRef then some "p0" else none
  let result ← match refResult with
    | some _ => pure Ty.int
    | none => pick ([.noneType, .int, .bool] ++ (varTypes env).filter (· matches .struct _)) .noneType
  let ctx : Ctx := { vars := own.reverse.map paramVar }
  let name := s!"f{i}"
  let body : GC (List Stmt) := do
    let ss ← genBlock env { sh with nesting := min sh.nesting 1 } (min sh.nesting 1)
    let folds ← foldAll env sh
    newStatement
    let ret ← match refResult with
      | some a => pure [Stmt.ret (some (.place (.var a)))]
      | none => if result == .noneType then pure [] else do
        pure [Stmt.ret (some (← genE env result sh.exprDepth))]
    pure (ss ++ folds ++ [checkpoint name] ++ ret)
  let (stmts, _) ← body.run ctx
  let origin := refResult.map fun a => [a]
  pure (⟨name, params, result, stmts, origin⟩, { name, params, result, origin })

/-- A program over the whole subset, of the shape `sh`. -/
def genProgram (sh : Shape := {}) : G Program := do
  let features ← genFeatures
  let mut env : Env := { features }
  let mut structs : List StructDecl := []
  let ns ← if features.structs then between 1 3 else pure 0
  for i in List.range ns do
    let si ← genStruct env i
    env := { env with structs := env.structs ++ [si] }
    structs := structs ++ [si.decl]
  let nf ← if features.calls then between 1 4 else pure 0
  let mut funs : List FunDecl := []
  for i in List.range nf do
    let (fd, fi) ← genFunction env sh i
    env := { env with funs := env.funs ++ [fi] }
    funs := funs ++ [fd]
  let main : GC (List Stmt) := do
    let body ← genBlock env sh sh.nesting
    pure (accDecl :: body ++ (← foldAll env sh) ++ [checkpoint "main"])
  let (body, _) ← main.run {}
  let prog : Program := { structs, funs := funs ++ [⟨"main", [], .noneType, body, none⟩] }
  pure { prog with order := prog.declOrder }

end MojoGrimoireGen.Full
