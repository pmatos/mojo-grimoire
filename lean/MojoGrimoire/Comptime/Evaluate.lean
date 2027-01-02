import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Comptime.BuiltValues
import MojoGrimoire.Comptime.Norm
import MojoGrimoire.Comptime.Scope

/-!
The value of an expression computed at compile time.

It is the value that the same expression has in a function of the program,
`def value() -> T: return e`, run by the rules of the running program. What
it prints is lost. A run that fails rejects the program
(`tests/sweep/comptime/README.md`).

A value then stands in the program as an expression that gives it: a literal
for a number, a `Bool` or a string, and a literal of its type for a list, an
array, a tuple or an `Optional`, or a call of its type (`builtFrom?`). A struct of the program stands as the
function `make` tells, since no call of its own initializers may give it: a
use of a constant runs no initializer.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse

mutual
/-- The declaration of `askedVariable` in a statement: its type and what
initializes it. -/
def Stmt.valueDecl : Stmt → Option (Ty × Option Expr)
  | .decl x t e => if x == askedVariable then some (t, e) else none
  -- A view, whose type `typeWhere` finds.
  | .refDecl x e => if x == askedVariable then some (.unknown, some e) else none
  | .ifElse _ a b => Stmt.blockValueDecl a <|> Stmt.blockValueDecl b
  | .whileLoop _ body => Stmt.blockValueDecl body
  | _ => none

/-- The declaration of `askedVariable` in a block (`Stmt.valueDecl`). -/
def Stmt.blockValueDecl : List Stmt → Option (Ty × Option Expr)
  | [] => none
  | s :: rest => Stmt.valueDecl s <|> Stmt.blockValueDecl rest
end

/-- Whether `fd` is the initializer that makes a constant from the values of its
fields (`madeMark`). -/
def isMadeInit (fd : FunDecl) : Bool := (fd.params[1]?).any (·.ty == .struct madeMark)

/-- Whether `fd` is an initializer that no source declares so (`addInit`). -/
def isAddedInit (fd : FunDecl) : Bool :=
  isMadeInit fd || fd.params.any (·.name.startsWith "$of")

/-- The name `key` of a declaration in `Program.defaults`, in the program `p`:
the last plain initializer of a struct counts the added ones before it
(`addInit`). -/
def countedKey (p : Program) (key : Name) : Name :=
  match key.splitOn "." with
  | [s, m] =>
    let last := (findStruct p s).bind fun (sd : StructDecl) =>
      let added := sd.earlierInits.countP isAddedInit
      if sd.init.any (!isAddedInit ·) && added > 0 then some (sd.earlierInits.length - added, sd.earlierInits.length) else none
    match last with
    | some (k, n) => if m == overloadName "__init__" k then s ++ "." ++ overloadName "__init__" n else key
    | none => key
  | _ => key

/-- The program `prog` with the default values that the declarations of `source`
have and `prog` does not record yet, and with what the markers of their parameters say of the number of arguments, such
as `*xs`. The pass that checks every declaration
records them at the turn of each, but a call may come before. `0` stands for
each value, since a type depends only on which parameters have one. A function
that is one of several of its name is left out: its key may be another there. The last initializer of a struct may
have another place there (`countedKey`). -/
def withLaterDefaults (source prog : Program) : Program :=
  let recorded := Std.HashSet.ofList (prog.defaults.map (·.1))
  let marked := Std.HashSet.ofList (prog.markers.map (·.1))
  let added := prog.structs.any (·.replacedInits.any isAddedInit)
  let at_ (key : Name) : Name := if added then countedKey prog key else key
  let later := source.defaults.filterMap fun (key, ds) =>
    if recorded.contains (at_ key) || repeats source (baseName key) then none else some (at_ key, ds.map fun (x, _) => (x, .int 0))
  let markers := source.markers.filterMap fun (key, m) =>
    if marked.contains (at_ key) || repeats source (baseName key) then none else some (at_ key, { m with refs := [] })
  if later.isEmpty && markers.isEmpty then prog else
  { prog with defaults := prog.defaults ++ later, markers := prog.markers ++ markers }

/-- What inference makes of the function `fd` beside the declarations of `prog`, as the body being read sees them. -/
def inferWhere (prog : Program) (fd : FunDecl) : M FunDecl := do
  let st ← get
  let prog := if st.checking then withLaterDefaults st.source prog else prog
  let (fd, r) := (st.ready.elim (ready prog) (·.follow prog)).infer { fd with body := withUnseen st.unseen fd.body }
  modify fun st => { st with ready := some r }
  pure fd

/-- The type that the expression `e` has where the function `within` stands,
after the statements that `wrap` puts before it, with what inference makes
of it. The type `t` is expected of it, if it is known. Only the function that
declares `askedVariable` is inferred, beside the declarations of `prog`. -/
def typeWhere (prog : Program) (within : FunDecl) (wrap : List Stmt → List Stmt) (t : Ty) (e : Expr) :
    M (Option (Ty × Expr)) := do
  let typed (e : Expr) :=
    inferWhere prog { within with name := askedVariable, origin := none, body := wrap [.decl askedVariable t (some e)] }
  let fd ← typed e
  -- A conditional expression stands before the declaration, which then has no
  -- initializer.
  let some (t, e') := Stmt.blockValueDecl fd.body | return none
  if t == .unknown && e'.isSome then
    -- Only an array of them tells the type of a view.
    let some (.array u _, _) := Stmt.blockValueDecl (← typed (.list .unknown [e])).body | return none
    return if isView u then some (u, e'.getD e) else none
  pure (if t == .unknown then none else some (t, e'.getD e))

/-- The type that the text `s` is, as an annotation reads it. -/
def readType (s : String) : Ty :=
  let toks := (lex s).toOption.getD []
  match (annotation (10 * toks.length + 100)).run (textState s toks) with
  | .ok (t, _) => t
  | .error _ => .struct s

/-- The type `t` as a program writes it: a type of tuples or of optional
values is the application of the generic type again. -/
def writtenTy (t : Ty) : Ty :=
  if t == staticText then staticString else
  if t == noneTy then t else
  match t with
  | .struct s =>
    if isAppliedName s then readType s else t
  | t => t

/-- The names under which the steps of a value of tuples or optional ones
stand, in the order of the elements. -/
def elementValues (fs : List (Name × Value)) : List Value :=
  match fs with
  | [(f, .list es _)] => if f == heldField then es.toList else [.list es 0]
  | fs => fs.map (·.2)

/-- The expression `e`, which gives a value where the type `t` is expected,
so that it has this type wherever it stands. -/
def typed (t : Ty) (e : Expr) : Expr :=
  match t, e with
  | .num k, .int n => .num (.ofInt k n)
  | .string, .str s => .call "String" [.str s]
  | _, e => e

/-- Expressions that give the values `vs`, whose types are `ts`, or the last
of them. -/
def reifyAll {m : Type → Type} [Monad m] (reify : Value → Ty → m Expr) :
    List Value → List Ty → m (List Expr)
  | [], _ => pure []
  | v :: vs, ts => do
    let e ← reify v (ts.headD .unknown)
    pure (e :: (← reifyAll reify vs (if ts.length > 1 then ts.tail else ts)))

/-- The name of the function of number `n` among those that stand as structs in the program `prog`
(`calledStruct`), by the function that gives it as a value (`valueMaker`). -/
def calledFunction? (prog : Program) (n : Int) : Option Name :=
  prog.funs.findSome? fun fd => match fd.body with
    | [.ret (some (.call _ [.int i]))] =>
      if i == n && fd.name.startsWith (valueMaker "") then some (fd.name.drop (valueMaker "").length).toString else none
    | _ => none

/-- The call `e` that makes a value of the type `t`, with its type before it as brackets give it, if all of its origins
are the static one: no value of compile time refers to a place of the running program. -/
def withStaticOrigins (t : Ty) (e : Expr) : Expr :=
  match t, e with
  | .struct x, .call s _ =>
    let (b, os) := heldParts x
    if b == s && !os.isEmpty && os.all (·.2 matches .static) then .list t [e] else e
  | _, e => e

/-- The expression that gives the value `v` of the type `t` where that type
is expected, `fuel` levels deep. `make` gives a value of a struct of the
program from its fields. -/
def reify (prog : Program) (make : Name → List (Name × Expr) → M Expr) : Nat → Value → Ty → M Expr
  | 0, _, _ => outside "a constant too deeply nested"
  | n + 1, v, t => match v, t with
    | .int k, _ | .intLit k, _ => pure (.int k)
    | .num x, _ => pure (.num x)
    | .bool b, _ => pure (.bool b)
    | .string s, _ => pure (.str s)
    | .none, _ => pure (.call noneCall [])
    | .struct "StaticString[]" [(_, .string s)], _ => pure (.str s)
    | .fn f, _ => pure (.place (.var f))
    | .error m, .struct s => pure (.call s [.str m])
    | .list es _, .list u | .list es _, .array u _ => do
      pure (.list t (← reifyAll (reify prog make n) es.toList [u]))
    | .struct s fs, t =>
      if calledTy (.struct s) then match fs with
        | [(_, .int n)] => match calledFunction? prog n with
          | some f => pure (.place (.var f))
          | none => outside "a function that is not there"
        | _ => outside "a function that is not there"
      else if let some (vs, u) := builtFrom? prog s fs then do
        let es ← reifyAll (fun v t => do pure (typed t (← reify prog make n v t))) vs [u]
        pure (if isStaticTupleName s then .list (.struct s) es else .call s es)
      else if s == noneTypeName then pure (.call s [.call noneCall []])
      else if let some ts := (tupleTypes? prog t).orElse fun _ => (heldTy? prog t).map ([·]) then do
        pure (.list (writtenTy t) (← reifyAll (reify prog make n) (elementValues fs) ts))
      else do
        let some sd := findStruct prog s | outside s!"a constant of the type `{s}`"
        let es ← reifyAll (reify prog make n) (fs.map (·.2)) (sd.fields.map (·.2))
        if sd.methods.any (·.name == wholeMethod) then return .call wholeCall (.list (writtenTy t) [] :: es)
        if genericOf? s == some "Atomic" then return .list (writtenTy t) es
        if isAppliedName s then outside "a constant of a type whose values no literal gives"
        withStaticOrigins t <$> make s ((fs.map (·.1)).zip es)
    | _, _ => outside "a constant of a type whose values no literal gives"

/-- The fuel of a run at compile time. -/
def evalFuel : Nat := 1000000

/-- The names in what a body reaches: of functions, and of structs. A static
method stands there as `S.m`. -/
def reachedNames (rs : List Reached) : List Name :=
  rs.flatMap fun
    | .callee f | .value f => if f.contains '.' then [f, (f.splitOn ".").headD f] else f :: mlirReaches f
    | .method m => if m == "__mlir_index__" then [machineIndexName] else []

/-- The name of a struct or a function without the arguments in brackets. -/
def familyOf (f : Name) : Name := (f.splitOn "[").headD f

/-- What a value of the struct `sd` leads to: its methods and its fields. -/
def structLeads (sd : StructDecl) : List Name :=
  let bodies := (sd.init.toList ++ sd.replacedInits ++ sd.methods).flatMap FunDecl.reaches
  let deinit := (sd.deinit.map (Stmt.listReaches · [])).getD []
  reachedNames (sd.fields.foldr (fun f tail => Ty.reaches tail f.2) (bodies ++ deinit))

/-- The names that `todo` leads to in the program `prog`, with those of
`found`. The first argument bounds the number of steps. -/
def ledTo (prog : Program) : Nat → List Name → Std.HashSet Name → Std.HashSet Name
  | 0, _, found | _, [], found => found
  | n + 1, f :: todo, found =>
    if found.contains f then ledTo prog n todo found
    else
      let funs := (prog.funs.filter (·.name == f)).flatMap fun fd => reachedNames (FunDecl.reaches fd)
      let structs := (prog.structs.filter fun sd => sd.name == f || familyOf sd.name == f).flatMap structLeads
      ledTo prog n (funs ++ structs ++ todo) (found.insert f)

/-- The program `prog` with only those of its functions and structs that the
expression `e`, of the type `t`, leads to. Traits stay. -/
def neededBy (prog : Program) (t : Ty) (e : Expr) : Program :=
  let traits := prog.structs.filter fun sd => sd.trait || sd.archetype
  let inferred := inferredCalls ++ [outputName]
  let found := ledTo prog 1000000 (reachedNames (Expr.reaches e (Ty.reaches [] t)) ++ traits.flatMap structLeads ++
    inferred.filter fun f => prog.funs.any (·.name == f) || prog.structs.any (·.name == f)) {}
  { prog with
    funs := prog.funs.filter (found.contains ·.name)
    structs := prog.structs.filter fun sd =>
      sd.trait || sd.archetype || found.contains sd.name || found.contains (familyOf sd.name) }

/-- The program `prog` as a computation of compile time runs it: it ends at an
instruction that the text of a function of the library calls (`heldInstruction`), of which it has none. -/
def withoutHeld (prog : Program) : Program :=
  let held (f : FunDecl) := heldFunctions.any (heldInstruction · == f.name)
  let ending : List Stmt := [.expr (.call "$outside" [.str crashReport])]
  let funs := prog.funs.map fun f => if held f then { f with body := ending } else f
  if prog.funs.any held then { prog with funs } else prog

/-- The inferred program `prog` with the square roots that compile time computes: of a number that is infinite, NaN or
negative there is none, nor of the parts of a complex number that are integers, and the computation ends (#2507). -/
def finiteRoots (prog : Program) : Program :=
  let ending : Stmt := .expr (.call "$outside" [.str (crashReport ++ "a square root at compile time")])
  mapFuns prog fun fd => match fd.body with
    | [.ret (some (.call f [x]))] =>
      if f == unmetMark ++ complexRoot then { fd with body := [ending, .ret (some x)] }
      else if (numberCall? f).any fun (g, t) => g == "sqrt" && t matches .float _ then
        let zero : Expr := .binary .sub x x
        { fd with body := .ifElse (.binary .or (.binary .ne zero zero) (.binary .lt x zero)) [ending] [] :: fd.body }
      else fd
    | _ => fd

/-- The constant that the name `e` of a function is, whose type `u` has a `ref` parameter, where `t` is expected: it
stays a name (#934), and one of several functions is named by its own copy (`withOverloadedValues`). -/
def namedConstant (prog : Program) (sc : Scope) (t : Ty) (e e' : Expr) (u : Ty) : M (Expr × Ty) := do
  let .funRef f := e' | reject sc .failedEvaluation
  if isAmbiguousName f then
    reject sc (if (valuesOf prog (markedBaseName f) t).isEmpty then .typeMismatch t .unknown else .ambiguousCall (markedBaseName f))
  let g := baseName f
  if prog.funs.countP (baseName ·.name == g) > 1 then
    return (.place (.var (overloadCopy g (((f.drop (g.length + 1)).toString.toNat?).getD 0))), u)
  if let some fd := findFun prog f then
    unless t == .unknown || constantConverts prog fd t do reject sc (.typeMismatch t (functionTy prog fd))
  pure (e, u)

/-- Whether a run at compile time that stops outside the subset with the report `what`
is one that the compiler cannot do either: one that ends the program, a division by zero, a shift by
a negative count or by one that is not less than the width of the type, or an operation on
indices without a result. -/
def neverComputed (what : String) : Bool :=
  what.startsWith crashReport || what.startsWith noIndexReport || what == zeroDivision ||
    what == "a shift by a count outside the width of its type"

mutual
/-- The statement `s` as it runs at compile time, where no output can be flushed: a
`print` with `flush=True` stops the run. -/
def Stmt.unflushed : Stmt → Stmt
  | .print es => if (es.map splitKeyword).contains (some "flush", .bool true) then .expr (.call "$outside" [.str (crashReport ++ "a `flush` at compile time")]) else .print es
  | .ifElse c a b => .ifElse c (Stmt.blockUnflushed a) (Stmt.blockUnflushed b)
  | .whileLoop c body => .whileLoop c (Stmt.blockUnflushed body)
  | s => s

/-- The statements `ss`, each as `Stmt.unflushed` gives it. -/
def Stmt.blockUnflushed : List Stmt → List Stmt
  | [] => []
  | s :: ss => Stmt.unflushed s :: Stmt.blockUnflushed ss
end

/-- The program where each closure is in memory: at compile time what the body of a closure changes in it
lasts until the next call, also in one that the running program holds in registers (#2504). -/
def closuresInMemory (p : Program) : Program :=
  if !p.structs.any (isClosureName ·.name) then p else
  { p with structs := p.structs.map fun sd => if !isClosureName sd.name then sd else
      { sd with registerPassable := false, conformances := sd.conformances.map fun k => if k == trivialTrait || k == registerTrait then "Movable" else k } }

/-- The value of the expression `e`, of which the type `t` is expected, in
the program `prog`, with its type. Its functions are read, and `e` holds
nothing left to look up. What `e` does not need is left out, since
each value would check all of it again. An error is that of the whole
program. -/
def evaluate (prog : Program) (make : Name → List (Name × Expr) → M Expr) (sc : Scope) (t : Ty) (e : Expr) :
    M (Expr × Ty) := do
  let prog := closuresInMemory (withoutHeld prog)
  let main (ss : List Stmt) (r : Ty) (f : Name) : FunDecl := ⟨f, [], r, ss, none, false⟩
  let some (u, e') ← typeWhere prog (main [] .noneType askedVariable) id t e
    | reject sc .failedEvaluation
  if takesReference u then return ← namedConstant prog sc t e e' u
  match e', t with
  | .int _, .unknown => return (e', u)
  | .num _, _ | .bool _, _ => if u matches .num _ | .bool then return (e', u)
  | .str _, .unknown => return (e', u)
  | .int _, .int => return (typed .int e', u)
  | _, _ => pure ()
  let unseen := (← get).unseen
  let whole (prog : Program) : Program :=
    let prog := mapFuns prog fun fd => { fd with body := Stmt.blockUnflushed fd.body }
    finiteRoots <| inferRaw { prog with
      funs := prog.funs.filter (·.name != "main") ++
        [main (withUnseen unseen [.ret (some e)]) (writtenTy u) askedVariable, main [.discard (.call askedVariable [])] .noneType "main"]
      order := [] }
  let part := whole (neededBy prog t e)
  let checked := checkedElaboration part
  let (program, checked) := if checked.isOk then (part, checked) else
    let all := whole prog
    (all, checkedElaboration all)
  match checked with
  | .error r => throw (.rejected (unmarked (← get) ⟨sc.within.name, r.error⟩))
  | .ok ir =>
    let ir := ir.indexed
    let some fd := findFun ir askedVariable | reject sc .failedEvaluation
    let machine : Machine := ⟨#[], #[], maxDepth, Thunk.mk fun _ => trivialStructs ir.structs, none, [], none, .ofStructs ir.structs ir.decorators, {}⟩
    match (callFun ir evalFuel fd []).run machine with
    | (.ok (.value v), _) => return (typed u (← reify program make 100 v u), if u == staticText then .string else u)
    | (.ok (.ref _), _) => outside "a reference computed at compile time"
    | (.error (.outside what), _) => if neverComputed what then reject sc .failedEvaluation else outside what
    | (.error (.error .outOfFuel), _) => outside "compile-time code that runs too long"
    | (.error _, _) => reject sc .failedEvaluation

end MojoGrimoire.Comptime
