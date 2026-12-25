import MojoGrimoireGen.Full.Block
import MojoGrimoireGen.Full.Traits
import MojoGrimoireGen.Full.Keywords

/-!
The declarations of the generator over the whole subset (#501): structs,
functions and `main`.

A program draws its features first, then up to three structs, each with
number and `Bool` fields, fields of the structs before it and of a tuple
type of scalars, so that no
struct holds itself. A struct is copied implicitly, explicitly or not at
all, never more freely than its fields; it is `@fieldwise_init` or has an
`__init__` of its own, never both (D-0016); when the program draws
destructors, it has a `__deinit__` that prints, so that when values are
destroyed shows in the output (#502); and it may have getters and
setters. No struct holds a `List`, so none is on a cycle
through one.

Then up to four functions, each of which may call only the ones before it,
so that the calls are acyclic and every program terminates, under the
native stack limit (#426). A parameter takes each convention: `read`,
`mut`, `var`, and `ref`; a function returns nothing, a value, or its
`ref` parameter, `-> ref [a] Int`, and takes the checksum's accumulator
last, `mut h: Int` (`MojoGrimoireGen.Checksum`). Each body ends by folding
every number and `Bool` that its variables hold into the checksum, printing
it, and its one `return`. A function may be declared `raises`, and so may
`main`, whose error ends the program. Last, `main`, which declares the accumulator
first and ends the same way, so that every value it computes is seen.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- The features of a program: each is on with a probability of 3 in 4 or of 1
in 2. A program with views has lists. -/
def genFeatures : G Features := do
  let structs ← chance 3 4
  let views ← chance 1 2
  pure { structs, deinits := ← chance 3 4, methods := ← chance 3 4,
         lists := views || (← chance 3 4), calls := ← chance 3 4, refs := ← chance 3 4,
         transfers := ← chance 3 4, loops := ← chance 3 4,
         fors := ← chance 3 4, exits := ← chance 3 4, owners := ← chance 1 2,
         numbers := ← if ← chance 1 2 then genNumbers else pure [], strings := ← chance 1 2,
         tuples := ← chance 1 2, optionals := ← chance 1 2, conditionals := ← chance 1 2, raising := ← chance 1 2, traits := ← chance 1 2,
         keywords := ← chance 1 2, views,
         library := ← chance 1 2, comprehensions := ← chance 1 2, dicts := ← chance 1 2, comptime := ← chance 1 2 }

/-- The struct `S{i}`, whose fields may be of the structs of `env`. -/
def genStruct (env : Env) (i : Nat) : G SInfo := do
  let n ← between 1 3
  let fields ← (List.range n).mapM fun j => do
    let structTys := env.structs.map (.struct ·.name)
    let t ← if !structTys.isEmpty && (← chance 1 4) then pick structTys .int
      else if !env.tuples.isEmpty && (← chance 1 4) then pick env.tuples .int
      else if !env.optionals.isEmpty && (← chance 1 5) then pick env.optionals .int
      else pick (.int :: env.scalars) .int
    pure (s!"f{j}", t)
  let wanted ← pick [Copying.none, .explicit, .implicit] .none
  let copying := fields.foldl (fun c (_, t) => meetCopying c (env.copying t)) wanted
  let scalarFields := fields.filter (isScalar ·.2)
  let getters ← if env.features.methods then
      scalarFields.filterMapM fun (f, t) => do
        if ← chance 1 2 then pure (some (s!"get_{f}", f, t)) else pure none
    else pure []
  let setters ← if env.features.methods then
      (scalarFields.filter (·.2 != .bool)).filterMapM fun (f, t) => do
        if ← chance 1 2 then pure (some (s!"add_{f}", f, t)) else pure none
    else pure []
  let checks ← if env.features.methods && env.features.raising then
      scalarFields.filterMapM fun (f, t) => do
        if ← chance 1 2 then pure (some (s!"try_get_{f}", f, t)) else pure none
    else pure []
  let puts ← if env.features.methods && env.features.raising then
      (scalarFields.filter (·.2 != .bool)).filterMapM fun (f, t) => do
        if ← chance 1 2 then pure (some (s!"try_set_{f}", f, t)) else pure none
    else pure []
  pure { name := s!"S{i}", fields, copying, fieldwise := ← chance 2 3,
         deinit := env.features.deinits, getters, setters, checks, puts }

/-- The declaration of a struct. -/
def SInfo.decl (si : SInfo) : StructDecl :=
  let self : Param := ⟨.read, "self", .struct si.name⟩
  let init : Option FunDecl := if si.fieldwise then none else
    let params := si.fields.map fun (f, t) =>
      Param.mk (if isScalar t then .read else .owned) s!"a_{f}" t
    let body := si.fields.map fun (f, t) => Stmt.assign (.field (.var "self") f)
      (if isScalar t then .place (.var s!"a_{f}") else .transfer (.var s!"a_{f}"))
    some ⟨"__init__", ⟨.out, "self", .struct si.name⟩ :: params, .noneType, body, none, false⟩
  let shown := (si.fields.filter (printable ·.2)).map fun (f, _) =>
    Expr.place (.field (.var "self") f)
  let deinit := if si.deinit then some [Stmt.print (.str s!"~{si.name}" :: shown)] else none
  let getters := si.getters.map fun (m, f, t) =>
    FunDecl.mk m [self] t [.ret (some (.place (.field (.var "self") f)))] none false
  let setters := si.setters.map fun (m, f, t) =>
    FunDecl.mk m [{ self with conv := .mutable }, ⟨.read, "d", t⟩] .noneType
      [.assign (.field (.var "self") f)
        (.binary .add (.place (.field (.var "self") f)) (.place (.var "d")))] none false
  -- The methods that may raise do for a small number or text or `True`: a getter
  -- before it returns, a setter once it has changed the field.
  let raiseIf (f : Name) (t : Ty) : Stmt :=
    let p : Expr := .place (.field (.var "self") f)
    .ifElse (if t == .bool then p else .binary .lt p (if t == .string then .str "b" else .int 5)) [raiseError s!"{si.name}.{f}"] []
  let checks := si.checks.map fun (m, f, t) =>
    FunDecl.mk m [self] t [raiseIf f t, .ret (some (.place (.field (.var "self") f)))] none true
  let puts := si.puts.map fun (m, f, t) =>
    FunDecl.mk m [{ self with conv := .mutable }, ⟨.read, "d", t⟩] .noneType
      [.assign (.field (.var "self") f) (.place (.var "d")), raiseIf f t] none true
  { name := si.name, fields := si.fields, copying := si.copying, fieldwiseInit := si.fieldwise,
    init, deinit, methods := getters ++ setters ++ checks ++ puts ++ si.impls,
    conformances := copyingTraits si.copying ++ si.conformances,
    statics := (si.methods.filter fun m => m.receiver == .static).map (·.name) }

/-- A parameter of a function, named `p{j}`. `ref` and `mut` take a string,
a struct, a tuple or a list, whose place the caller passes; `read` and `var` any type. -/
def genParam (env : Env) (j : Nat) : G Param := do
  if env.features.views && env.features.lists && (← chance 1 3) then
    let u ← pick (.int :: env.scalars ++ env.elems ++ env.elems) .int
    return ⟨.read, s!"p{j}", viewTy u (← pick [.inferred, .changing] .inferred)⟩
  let t ← pick (varTypes env) .int
  let byPlace := !isScalar t || t == .string
  let conv ← if byPlace then pick [Conv.read, .read, .mutable, .owned, .ref] .read
    else pick [Conv.read, .read, .owned] .read
  pure ⟨conv, s!"p{j}", t⟩

/-- The variable that a parameter is inside its function. -/
def paramVar (p : Param) : Var :=
  match p.conv with
  | .read | .ref => if let .listIter _ (.view access) := p.ty then
      { name := p.name, ty := p.ty, mutable := access == .changing, pinned := true } else { name := p.name, ty := p.ty, mutable := false, pinned := true }
  | .mutable => { name := p.name, ty := p.ty, pinned := true }
  | _ => { name := p.name, ty := p.ty }

/-- The folds into the checksum that end a function: of every number and
`Bool` that a variable holds, itself or in its fields, and half of the time
those in the elements of a list, in a loop. -/
def foldAll (env : Env) (sh : Shape) : GC (List Stmt) := do
  newStatement
  let c ← get
  let folds (v : Var) := (paths env v).flatMap fun (p, t) =>
    if isScalar t then fold sh.verbose (.place p) t
    else if (heldTy? t).isSome && printable t then [.print [.place p]] else []
  let each ← (c.vars.reverse.filter (readable c)).mapM fun v => do
    if (heldTy? v.ty).isSome && v.minLen == 0 && (← lift (chance 1 2)) then
      let body := folds { v with minLen := 1 }
      return if body.isEmpty then [] else [.ifElse (.place (.var v.name)) body []]
    if let some (k, u) := pairTys? v.ty then
      if isScalar u && (← lift (chance 1 2)) then return [.print [.place (.var v.name)]]
      let (i, x) ← lift do pure (← fresh "i", ← fresh "x")
      let loop (t : Ty) (source : Expr) (body : List Stmt) : Stmt :=
        Head.loop { binding := .plain, source, bound := [{ name := x, ty := t }] } body
      if ← lift (chance 1 2) then
        let keys ← lift (pick [.place (.var v.name), .method (.var v.name) "keys" []] (.int 0))
        return [loop k keys (fold sh.verbose (.place (.var x)) k),
          loop u (.method (.var v.name) "values" []) (folds { name := x, ty := u })]
      let body := fold sh.verbose (.place (.field (.var i) "key")) k ++
        .refDecl x (.place (.field (.var i) "value")) :: folds { name := x, ty := u }
      return [Head.loop { binding := .plain, source := .method (.var v.name) "items" [], bound := [{ name := i, ty := u }] } body]
    let some u := rowTy? v.ty | pure (folds v)
    if !env.features.fors || env.copying (.list u) == .none || (← lift (chance 1 2)) then return folds v
    let x ← lift (fresh "x")
    let body := folds { name := x, ty := u }
    let head : Head := { binding := .plain, source := .place (.var v.name), bound := [{ name := x, ty := u }] }
    pure (if body.isEmpty then [] else [head.loop body])
  pure each.flatten

/-- The function `f{i}` of the shape `sh`, which may call the functions of
`env` and takes the values `values` in brackets, unless it has type parameters. -/
def genFunction (env : Env) (sh : Shape) (values : List (Name × Ty)) (i : Nat) : G (FunDecl × FInfo) := do
  -- A function that returns a reference takes its origin first, as
  -- `ref p0: T` of a scalar type `T`, and returns it: a reference into a field of a `ref`
  -- parameter does not escape a function that is not a method.
  let returnsRef ← if env.features.refs then chance 1 4 else pure false
  let n ← below 4
  let others ← (List.range n).mapM fun j => genParam env (j + if returnsRef then 1 else 0)
  let refTy ← pick (.int :: env.scalars) .int
  let bounds ← if returnsRef then pure [] else genBounds env
  let values := if bounds.isEmpty then values else []
  let generic ← (bounds.zip (List.range bounds.length)).mapM fun ((x, b), j) => genericParam x b (n + j)
  let env := { env with structs := env.structs ++ bounds.map fun (x, b) => b.archetype env x }
  let own := if returnsRef then ⟨.ref, "p0", refTy⟩ :: others else others ++ generic
  let params := own ++ [accParam]
  let refResult : Option Name := if returnsRef then some "p0" else none
  let result ← match refResult with
    | some _ => pure refTy
    | none => pick ([.noneType] ++ env.scalars ++ (varTypes env).filter (!isScalar ·)) .noneType
  let raises ← if env.features.raising then chance 1 2 else pure false
  let ctx : Ctx := { vars := own.reverse.map fun p => { paramVar p with
      kept := env.isArchetype p.ty, partsKept := raises && p.conv == .mutable && showsEnd p.ty }, raises,
                         valued := !values.isEmpty,
                         consts := values.map (fun (x, t) => { name := x, ty := t, small := true }) ++ env.consts }
  let name := s!"f{i}"
  let body : GC (List Stmt × Ty) := do
    let consts ← if env.features.comptime && (← lift (chance 1 3)) then localConsts else pure []
    let ss ← genBlock env { sh with nesting := min sh.nesting 1 } (min sh.nesting 1)
    let folds ← foldAll env sh
    newStatement
    -- A generic function gives a value of its type parameter when it can.
    let given ← match bounds with
      | (x, _) :: _ => if ← lift (chance 1 2) then attempt (archetypeOf env (.struct x)) else pure none
      | [] => pure none
    let (ret, result) ← match refResult, given, bounds with
      | some a, _, _ => pure ([Stmt.ret (some (.place (.var a)))], result)
      | none, some e, (x, _) :: _ => pure ([Stmt.ret (some e)], .struct x)
      | none, _, _ => if result == .noneType then pure ([], result) else do
        let e ← if (heldTy? result).isSome then Prod.fst <$> optionalFor env result sh.exprDepth
          else genE env result sh.exprDepth
        pure ([Stmt.ret (some e)], result)
    pure (consts ++ ss ++ folds ++ [checkpoint name] ++ ret, result)
  let ((stmts, result), _) ← body.run ctx
  let origin := refResult.map fun a => [a]
  pure (⟨name, params, result, stmts, origin.map (·.map fun a => { root := a }), raises⟩, { name, params, result, origin, raises, bounds })

/-- A program over the whole subset, of the shape `sh`. -/
def genProgram (sh : Shape := {}) : G Program := do
  let features ← genFeatures
  let mut env : Env := { features }
  if features.tuples then env := { env with tuples := [← genTupleTy env.scalars] }
  if features.optionals then
    env := { env with optionals := [optionalTy (← pick (env.scalars ++ env.tuples) .int)] }
  let mut structs : List StructDecl := []
  if features.structs && features.traits then
    for i in List.range (← between 1 2) do
      let (sd, t) ← genTrait env sh i
      env := { env with traits := env.traits ++ [t] }
      structs := structs ++ [sd]
  let ns ← if features.structs then between 1 3 else pure 0
  for i in List.range ns do
    let si ← conform env sh (← genStruct env i)
    env := { env with structs := env.structs ++ [si] }
    structs := structs ++ [si.decl]
  -- The second tuple type may hold structs, so no struct holds it.
  if features.tuples && (← chance 1 2) then
    let owned := env.structs.map (.struct ·.name)
    let t ← genTupleTy (env.scalars ++ owned ++ owned)
    env := { env with tuples := (env.tuples ++ [t]).eraseDups }
  if features.optionals && !env.structs.isEmpty && (← chance 2 3) then
    let t ← pick (env.structs.map (.struct ·.name) ++ env.structs.map (.struct ·.name) ++ env.tuples) .int
    env := { env with optionals := (env.optionals ++ [optionalTy t]).eraseDups }
  if features.owners && features.lists then
    let ts := env.structs.map (.struct ·.name) ++ env.tuples ++ env.optionals
    if !ts.isEmpty then
      env := { env with elems := (← (List.range 2).mapM fun _ => pick ts .int).eraseDups }
  if features.dicts then
    let keys := [Ty.int, .int] ++ (features.numbers.filter (·.isInt)).map .num ++ if features.strings then [.string, .string] else [.bool]
    let owned := ((env.structs.map fun si => Ty.struct si.name) ++ env.tuples ++ env.optionals).filter (env.copying · != .none)
    let ts ← (List.range (← between 1 2)).mapM fun _ => do pure (dictTy (← pick keys .int) (← pick (env.scalars ++ owned ++ owned) .int))
    env := { env with dicts := ts.eraseDups }
  let mut constants : List CtConst := []
  if features.comptime then
    let (cs, ctx) ← fileConsts.run {}
    constants := cs
    env := { env with consts := ctx.consts }
  let nf ← if features.calls then between 1 4 else pure 0
  let mut funs : List FunDecl := []
  for i in List.range nf do
    let values ← if features.comptime && (← chance 2 3) then
        pick [[("n0", Ty.int)], [("n0", .int)], [("b0", .bool)], [("n0", .int), ("b0", .bool)]] []
      else pure []
    let (fd, fi) ← genFunction env sh values i
    env := { env with funs := env.funs ++ [{ fi with values := if fi.bounds.isEmpty then values else [] }] }
    funs := funs ++ [fd]
  let main : GC (List Stmt) := do
    let consts ← if features.comptime && (← lift (chance 1 3)) then localConsts else pure []
    let body ← genBlock env sh sh.nesting
    pure (consts ++ accDecl :: body ++ (← foldAll env sh) ++ [checkpoint "main"])
  let raises ← if features.raising then chance 1 4 else pure false
  let (body, _) ← main.run { raises, consts := env.consts }
  let generics := (env.funs.filter fun fi => !fi.bounds.isEmpty || !fi.values.isEmpty).map fun fi =>
    (fi.name, (fi.bounds.map fun (x, b) => (x, b.names)) ++ fi.values.map fun (x, t) => (x, [if t == .int then "Int" else "Bool"]))
  let prog : Program := { structs, generics, constants, funs := funs ++ [⟨"main", [], .noneType, body, none, raises⟩] }
  let prog ← if features.keywords then namedProgram prog else pure prog
  pure (keyedProgram { prog with order := prog.declOrder })

end MojoGrimoireGen.Full
