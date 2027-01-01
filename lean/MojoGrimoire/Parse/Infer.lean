import MojoGrimoire.Parse.WholeDeaths
import MojoGrimoire.Parse.GenericCopies
import MojoGrimoire.Parse.DefaultInits
import MojoGrimoire.Parse.ConditionalStmts
import MojoGrimoire.Parse.Matching
import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.Shadows
import MojoGrimoire.Parse.KeywordPacks
import MojoGrimoire.Parse.OriginFunctions
import MojoGrimoire.Parse.BorrowedArgs
import MojoGrimoire.Parse.NeededRounds
import MojoGrimoire.Parse.InputSource
import MojoGrimoire.Parse.UngivenOrigins
import MojoGrimoire.Parse.InstanceRounds
import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.NeverReturns
import MojoGrimoire.Parse.ViewNames
import MojoGrimoire.Parse.PointerOrigins
import MojoGrimoire.Parse.With
import MojoGrimoire.Parse.OwnLoops
import MojoGrimoire.Parse.BoundErrors
import MojoGrimoire.Check.ErrorTypes

/-!
Type inference for what the parser leaves open: the type of a variable
declared as `var x = e`, and the type of a literal `[e₁, …, eₙ]`. This
module infers statements, functions and the program; inference inside an
expression, and what it expects there, is `MojoGrimoire.Parse.InferExpr`.

Each declaration of a set of overloads that the
model supports stands under a name of its own before inference starts
(`renameOverloads`, #417). A function that returns a reference borrows a
returned `p^`, which is the place `p^` too: the reference names `p`, which
is checked as for `return p`, and is not moved (`borrowReturned`, #1025).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The loop whose condition `test` comes after the statements `first`, which
run before each round, and whose body is `body`. -/
def testedLoop (first : List Stmt) (test : Expr) (body : List Stmt) : Stmt :=
  if first.isEmpty then .whileLoop test body
  else .whileLoop (.bool true) (first ++ .ifElse test [] [.loopExit .breakLoop] :: body)

/-- Infers the statement `s`, which is no loop and no `if`, before the statements `rest`
of its block, once the calls in it are bound (`bindCalls`, #1740). -/
def BodyScope.inferStmt (sc : BodyScope) (env : TyEnv) (s : Stmt) (rest : List Stmt) :
    List Stmt × TyEnv :=
  (sc.caseStmt env s rest).getD
    (sc.inferSimple env (env.takeElement sc.prog (bindCalls sc.prog env (env.entering sc.prog (markedStmt s)))) rest)

/-- The statements that find the places in the target of a `for`, whose statements start
its `body`, when it takes the tuple `x` apart (`keptTargets`, #1819), and what is in
scope after them. The first one marks them (`placeName`). -/
def loopKept (prog : Program) (result : Ty) (env : TyEnv) (x : Name) (body : List Stmt) : List Stmt × TyEnv :=
  let ms := (patternSplit body).1
  let kept := if isUnpacked x && !env.isLoopValue prog ms unpackDepth x then keptTargets prog env ms else []
  if kept.isEmpty then ([], env) else
  let mark := Stmt.decl (placeName ++ toString env.vars.length) .bool (some (.bool true))
  (mark :: kept).foldl (init := ([], env)) fun (ss, env) s =>
    let (s, env) := inferSimpleStmt prog result env s
    (ss ++ [s], env)

mutual
/-- Infers inside the statements of a block, in order, each simple one as
`BodyScope.inferSimple` says, once the calls in it are bound (`bindCalls`,
#1740). What the condition of an `if` or the iterable
of a `for` makes for its conditionals comes before the statement
(`BodyScope.lowerHead`, #1753), and what the condition of a loop makes comes
before each round. A `for`, whichever its
binding (`LoopBinding`), snapshots its
bounds in a fresh cursor before the first test. Every iteration advances
the cursor before the user body, so a `continue` reaches the next value.
Each cursor increases the number of names in scope, keeping nested and
successive loops distinct (#1029). -/
def inferBlock (prog : Program) (result : Ty) (out : Option Name) (env : TyEnv) :
    List Stmt → List Stmt
  | [] => []
  | .whileLoop c body :: rest =>
    if let some loop := BodyScope.matchLoop { prog, result, out } env c body
        fun env => inferBlock prog result out env body then
      loop :: inferBlock prog result out env rest
    else
    let plain := fun (_ : Unit) =>
      let (first, inner, c) := BodyScope.lowerHead { prog, result, out } env (bindExpr prog env c)
      testedLoop first (inferCond prog inner c) (inferBlock prog result out inner body) ::
        inferBlock prog result out env rest
    match c, body with
    | .call f [source], .decl x _ none :: body' =>
      match loopBinding? f with
      | some b =>
        let (first, env, source) := BodyScope.lowerHead { prog, result, out } env (bindExpr prog env source)
        if let some loop := env.dictLoop? prog (inferExpr prog env .unknown) x source b then
          let wrong := if isUnpacked x then loopMisfit prog loop.inner x body' else []
          first ++ loop.setup ++ (loop.run (wrong ++ inferBlock prog result out loop.inner body') ::
            inferBlock prog result out loop.outer rest)
        else
        let (x, loop) := env.loopOver prog x source b body'
        let loop := loop.located prog
        let wrong := if isUnpacked x then loopMisfit prog loop.inner x body' else []
        let (kept, inner) := loopKept prog result loop.inner x body'
        first ++ loop.setup ++ (loop.run (wrong ++ inferBlock prog result out inner body') kept ::
          inferBlock prog result out loop.outer rest)
      | none => plain ()
    | _, _ => plain ()
  | .ifElse (.call "$try" []) a b :: rest =>
    let guarded := { env with errors := { env.errors with guarded := true, allowed := true } }
    let (body, more) := match a with
      | [.ifElse (.call "$success" []) body more] =>
        (inferBlock prog result out guarded body, some (inferBlock prog result out env more))
      | a => (inferBlock prog result out guarded a, none)
    handledTry prog env body more (inferHandlers prog result out b) ++ inferBlock prog result out env rest
  | .ifElse (.call "$finally" []) a b :: rest =>
    finallyTry prog env (inferBlock prog result out env a) (inferBlock prog result out env b) ::
      inferBlock prog result out env rest
  | .ifElse c a b :: rest =>
    if c == withHead then .ifElse (.bool true) (inferBlock prog result out env a) [] :: inferBlock prog result out env rest
    else if let .call "$within" (.place m :: told) := c then
      let inner := { env with errors := { env.errors with exits := (env.errorExitAt? prog m told).map exitErrorTy } }
      BodyScope.within { prog, result, out } env env m told (inferBlock prog result out inner a) ++ inferBlock prog result out env rest
    else if c == .call "$else" [] && a matches [.whileLoop (.call "$ifcase" _) _] then
      .ifElse caseElse (inferBlock prog result out env a) (inferBlock prog result out env b) ::
        inferBlock prog result out env rest
    else if c matches .call "$body" _ then
      .ifElse c (inferBlock prog result out env.enteringBody a) [] :: inferBlock prog result out env rest
    else
    if let some (here, env) := BodyScope.matchStmt { prog, result, out } env c a rest
        (fun env => inferBlock prog result out env a) (fun env => inferBlock prog result out env b)
        (inferCases prog result out a) then
      here ++ inferBlock prog result out env rest
    else
    let (first, env, c) := BodyScope.lowerHead { prog, result, out } env (bindExpr prog env c)
    first ++ .ifElse (inferCond prog env c) (inferBlock prog result out env a)
      (inferBlock prog result out env b) :: inferBlock prog result out env rest
  | .expr (.call "$raise" args) :: rest =>
    -- `raise` of a t-string makes an error with its text (#1820).
    let args := match env.templateWriter raiseCallee args with
      | some (.call _ args) => args
      | _ => args
    let (here, env') := (raiseStmts prog env args).foldl (init := ([], env)) fun (here, env) s =>
      let (more, env) := BodyScope.inferSimple { prog, result, out } env (bindCalls prog env s) rest
      (here ++ more, env)
    here ++ misraised prog env here ++ inferBlock prog result out env' rest
  | .expr (.call "$mayRaise" ts) :: rest =>
    -- Only a `try` around it asks for these errors.
    let rest := inferBlock prog result out env rest
    if env.errors.guarded then .expr (.call mayRaiseCall ts) :: rest else rest
  | .refDecl x (.place p) :: .assign q e :: rest =>
    match storedLate prog env x p e with
    | some found =>
      let (here, env') := found.foldl (init := (([] : List Stmt), env)) fun (ss, env) s =>
        let (here, env) := BodyScope.inferStmt { prog, result, out } env s rest
        (ss ++ here, env)
      here ++ misraised prog env here ++ inferBlock prog result out env' rest
    | none =>
      let (here, env') := BodyScope.inferStmt { prog, result, out } env (.refDecl x (.place p)) (.assign q e :: rest)
      here ++ misraised prog env here ++ inferBlock prog result out env' (.assign q e :: rest)
  | s :: rest =>
    let (here, env') := BodyScope.inferStmt { prog, result, out } env s rest
    here ++ misraised prog env here ++ inferBlock prog result out env' rest

/-- The handlers of a `try` that the parser leaves in its second block, with
what infers their bodies. -/
def inferHandlers (prog : Program) (result : Ty) (out : Option Name) : List Stmt → List Handler
  | [.ifElse (.call "$except" ts) (.decl x _ (some (.call "$caught" [])) :: body) later] =>
    ⟨(operandTypes ts).head?, some x, (inferBlock prog result out · body)⟩ :: inferHandlers prog result out later
  | [.ifElse (.call "$except" ts) body later] =>
    ⟨(operandTypes ts).head?, none, (inferBlock prog result out · body)⟩ :: inferHandlers prog result out later
  | .decl x _ (some (.call "$caught" [])) :: body => [⟨none, some x, (inferBlock prog result out · body)⟩]
  | [] => []
  | body => [⟨none, none, (inferBlock prog result out · body)⟩]

/-- What inference makes of the block of each case of a `match`, whose
statements are `cases`, where its names stand for known parts (#1810). -/
def inferCases (prog : Program) (result : Ty) (out : Option Name) :
    List Stmt → List (TyEnv → List Stmt)
  | .ifElse _ b _ :: rest => (fun env => inferBlock prog result out env b) :: inferCases prog result out rest
  | _ :: rest => (fun _ => []) :: inferCases prog result out rest
  | [] => []
end

mutual
/-- The statement `s` of a function that returns a reference, but with each
`p^` it returns, also inside `s`, as the place `p^`, which the compiler
borrows (`borrowedTransfer`, #1025). -/
def borrowReturned : Stmt → Stmt
  | .ret value => .ret (value.map borrowedTransfer)
  | .ifElse c a b => .ifElse c (borrowReturnedIn a) (borrowReturnedIn b)
  | .whileLoop c body => .whileLoop c (borrowReturnedIn body)
  | s => s

/-- The statements of a block, each as `borrowReturned` gives it. -/
def borrowReturnedIn : List Stmt → List Stmt
  | [] => []
  | s :: rest => borrowReturned s :: borrowReturnedIn rest
end

/-- Whether the function `fd` is an instance of one with parameters, `f[Int]` or
`f__v1`, or a method of an instance of a struct, by its receiver, or by its
result for a hidden one of the library that makes a value without one. -/
def FunDecl.isInstance (fd : FunDecl) : Bool :=
  let named (x : Name) := x.endsWith "]" || ((x.splitOn "__v").drop 1).any (·.front.isDigit)
  let method := (fd.params ++ fd.resultOut.toList).any fun p => match p.ty with
    | .struct s => p.name == "self" && named s
    | _ => false
  named fd.name || method || fd.name.startsWith "$" && match fd.result with
      | .struct s => named s
      | _ => false

/-- What inference starts the body of the function `fd` from: the type it
expects of a returned value, the `out` parameter that is the result, if
any, and the types of the parameters, of which those taken `read` or
`ref` may not change, with the structs that the declarations resolve in
their order, `resolved` (`TyEnv.resolved`). A function that returns a
reference expects its result type of the value it returns: Mojo checks a
literal against that type before checking its memory origin (#1016). -/
def FunDecl.inferStart (prog : Program) (resolved : MojoGrimoire.Check.Resolutions) (fd : FunDecl) : Ty × Option Name × TyEnv :=
  let result := fd.resultOut.map (·.ty) |>.getD fd.result
  let fixed := fd.params.filter fun p => match p.ty with
    | .listIter _ (.view a) => a != .changing
    | _ => p.conv == .read || p.conv == .ref
  (result, fd.resultOut.map (·.name),
    { errors := { allowed := fd.raises, goal := if fd.raises.type == neverType then some neverType else if fd.raises then some (raisedTy prog fd) else none }
      vars := fd.params.map fun p => (p.name, p.ty)
      origins := (fd.params.filter (·.conv == .ref)).map fun p => (p.name, .parts [⟨p.name, []⟩], .same [p.name])
      fixed := fixed.map (·.name), resolved
      readParams := (fd.params.filter (·.conv == .read)).map (·.name), inInstance := FunDecl.isInstance fd })

/-- Infers inside a function, from its parameters (`FunDecl.inferStart`).
A function that returns a reference borrows the `p^` it returns
(`borrowReturned`), found once inference has made the `^` of a value
passed by register the place itself. A body that does not see some extension is inferred among what it sees (`Program.hiding`). The hidden variables of what views
show are numbered last (`numberedViews`). -/
def inferFun (prog : Program) (resolved : MojoGrimoire.Check.Resolutions) (fd : FunDecl) : FunDecl :=
  let (unseen, body) := unseenIn fd.body
  let prog := if unseen.isEmpty then prog else (prog.hiding unseen).indexed
  let fd := FunDecl.collectionTypes prog { fd with body }
  let (result, out, env) := FunDecl.inferStart prog resolved fd
  let body := inferBlock prog result out env fd.body
  { fd with body := withWholeDeaths prog fd.params (numberedViews (if fd.origin.isSome then borrowReturnedIn body else body)) }

/-- Infers inside a struct's initializer, destructor and methods. -/
def inferStruct (prog : Program) (resolved : MojoGrimoire.Check.Resolutions) (sd : StructDecl) : StructDecl :=
  { sd with
    init := sd.init.map (inferFun prog resolved)
    deinit := sd.deinit.map fun b =>
      let (unseen, b) := unseenIn b
      let prog := if unseen.isEmpty then prog else (prog.hiding unseen).indexed
      withWholeDeaths prog [⟨.deinit, "self", .struct sd.name⟩] <|
        numberedViews (inferBlock prog .noneType none { vars := [("self", .struct sd.name)], resolved } b)
    methods := sd.methods.map (inferFun prog resolved) }

/-- The program `prog` with its supported overload sets under their internal
names (`renameOverloads`), then with the methods of traits
(`supplyTraitMethods`) and each comparison default (`supplyComparisons`)
supplied, and with a copy of each function with `*xs` for each number of
arguments, and of each with `**k` for the names of those (`withPacks`, `withKeywords`), and the conversions that a
subscript may make late (`withLater`), so that each declaration of one name stands alone. -/
def supplied (prog : Program) : Program :=
  withLater (withPacks (withKeywords (supplyComparisons (supplyTraitMethods (renameInits (supplyDefaultInits (renameOverloads prog)))))))

/-- Infers inside every declaration of a program (`supplied`), so that
each call of an overloaded name names the declaration it runs. The structs that the declarations
resolve in their order, and what its callees resolve to, are found once for the program (#880). A program
with generic functions has the instances its calls name declared too
(`inferInstances`, #1333). The transfers that a call borrows become
borrowed places (`borrowProgram`, #1594). The functions that convert the errors that
leave a function come last (`withConversions`, #1918). -/
def inferDeclared (prog : Program) : Program :=
  let renamed := supplied prog
  let infer := fun (p : Program) =>
    let p := p.indexed
    let resolved := resolvedInOrder p
    borrowProgram (withConversions (Program.indexed
      { p with structs := p.structs.map (inferStruct p resolved), funs := p.funs.map (inferFun p resolved) }))
  if renamed.generics.isEmpty then infer renamed else inferInstances infer withBoundErrors renamed instanceRounds []

/-- The program `prog` with the types of its tuples declared, and what
inference makes of it (`inferDeclared`, `neededRounds`, #1332). -/
def inferWithTuples (prog : Program) : Program × Program :=
  let prog := writtenTuples prog
  neededRounds inferDeclared (withDestructors ((programCallNames prog).contains destructorName) prog) roundLimit

/-- Infers inside every declaration of a program (`inferWithTuples`), and then
writes out what its calls that never return use (`withNever`), and notes what
its generic functions copy (`withGenericCopies`), and a `ref` to a new value (`withHeldCopies`). -/
def inferProgram (prog : Program) : Program :=
  withHeldCopies prog (withGenericCopies (withNever (inferWithTuples prog).2))

/-- The program `raw`, as parsed, before the origins in its signatures are
found: the types that a variable hides are marked (`markHidden`), once each
type parameter stands for its archetype (`withArchetypes`), then
`Self` is resolved, then each declaration that shadows a variable of an
enclosing block takes a name of its own (`unshadow`, #1017). -/
def unlocated (raw : Program) : Program :=
  unshadow (resolveSelf (markHidden (withArchetypes raw)))

/-- The program `prog` as the origins in the signatures of `fds` need it: with the owners that it
names declared (`writtenTuples`) if one of them names what an owner holds, such as `origin_of(o[])`, or a dictionary. -/
def withOwners (prog : Program) (fds : List FunDecl) : Program :=
  if fds.any FunDecl.namesPointee then writtenTuples prog else prog

/-- The program `raw`, as parsed, as inference starts from it: the origins in
each signature of the program that `unlocated` gives are found
(`declaredOrigins`, #1822). -/
def lowered (raw : Program) : Program :=
  let prog := namesTuples (unlocated raw)
  declaredOrigins (withOwners prog (signatures prog)) prog

/-- What `lowered` makes of the function `fd`, which is not generic, but for
each `type_of(e)` in its signature, when the
program `raw` has it beside its other declarations. -/
def loweredFun (raw : Program) (fd : FunDecl) : FunDecl :=
  let fd := FunDecl.markNames raw (if raw.generics.isEmpty && !raw.funs.any takesWriter && !FunDecl.emptyBrackets fd then fd else FunDecl.explicitCalls raw fd)
  let fd := FunDecl.unshadow fd
  let fd := FunDecl.withTuples raw fd
  if FunDecl.namesPointer fd then FunDecl.origins (withOwners (if FunDecl.namesField fd then unlocated raw else raw) [fd]) fd else fd

/-- The program that inference starts from for the program `raw`, as parsed: the one that `lowered` gives, where a
struct stands for each type of functions that take any number of arguments (`withFunctionStructs`). -/
def startingProgram (raw : Program) : Program := lowered (withFunctionStructs raw)

/-- The program of the core calculus that the program `raw`, as parsed,
stands for: inference fills in what the program leaves open, from its `startingProgram`. The parser has already
bound the builtin type names that the program's structs take
(`MojoGrimoire.Parse.parseLines`). -/
def inferRaw (raw : Program) : Program :=
  withUngivenOrigins (inferProgram (startingProgram raw))

/-- Parses the text of a `.mojo` file into a program of the core calculus,
as `inferRaw` gives it. It does not check the constructs outside the
subset, which `MojoGrimoire.Parse.parseSubset` does. -/
def parse (source : String) : Except SyntaxError Program := do
  pure (inferRaw (withInput (← lex source) (← parseRaw source) []).1)

end MojoGrimoire.Parse
