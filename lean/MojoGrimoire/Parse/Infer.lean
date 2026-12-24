import MojoGrimoire.Parse.PreludeFields
import MojoGrimoire.Parse.ConditionalStmts
import MojoGrimoire.Parse.Matching
import MojoGrimoire.Parse.Overloads
import MojoGrimoire.Parse.Shadows
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.BorrowedArgs
import MojoGrimoire.Parse.InferRounds
import MojoGrimoire.Parse.InputSource
import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.NeverReturns
import MojoGrimoire.Parse.ViewNames
import MojoGrimoire.Parse.PointerOrigins
import MojoGrimoire.Parse.With
import MojoGrimoire.Parse.DictLoops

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
    (sc.inferSimple env (bindCalls sc.prog env (env.entering sc.prog s)) rest)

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
          first ++ loop.setup ++ (loop.run (inferBlock prog result out loop.inner body') ::
            inferBlock prog result out loop.outer rest)
        else
        let (source, t) := env.loopSource prog source
        let t := t.getD .unknown
        let (x, b) := env.loopTuple prog x source t b body'
        let loop := env.forLoop prog x source t b |>.located prog
        let wrong := if isUnpacked x then loopMisfit prog loop.inner x body' else []
        let (kept, inner) := loopKept prog result loop.inner x body'
        first ++ loop.setup ++ (loop.run (wrong ++ inferBlock prog result out inner body') kept ::
          inferBlock prog result out loop.outer rest)
      | none => plain ()
    | _, _ => plain ()
  | .ifElse c a b :: rest =>
    if c == withHead then .ifElse (.bool true) (inferBlock prog result out env a) [] :: inferBlock prog result out env rest
    else if let .call "$within" [.place m] := c then
      BodyScope.within { prog, result, out } env m (inferBlock prog result out env a) ++ inferBlock prog result out env rest
    else if c == .call "$else" [] && a matches [.whileLoop (.call "$ifcase" _) _] then
      .ifElse caseElse (inferBlock prog result out env a) (inferBlock prog result out env b) ::
        inferBlock prog result out env rest
    else if c matches .call "$body" _ then .ifElse c (inferBlock prog result out env a) [] :: inferBlock prog result out env rest
    else
    if let some (here, env) := BodyScope.matchStmt { prog, result, out } env c a rest
        (fun env => inferBlock prog result out env a) (fun env => inferBlock prog result out env b)
        (inferCases prog result out a) then
      here ++ inferBlock prog result out env rest
    else
    let (first, env, c) := BodyScope.lowerHead { prog, result, out } env (bindExpr prog env c)
    let inner := if c == .call "$try" [] then { env with guarded := true } else env
    first ++ .ifElse (inferCond prog env c) (inferBlock prog result out inner a)
      (inferBlock prog result out env b) :: inferBlock prog result out env rest
  | .refDecl x (.place p) :: .assign q e :: rest =>
    match storedLate prog env x p e with
    | some found =>
      let (here, env) := found.foldl (init := (([] : List Stmt), env)) fun (ss, env) s =>
        let (here, env) := BodyScope.inferStmt { prog, result, out } env s rest
        (ss ++ here, env)
      here ++ inferBlock prog result out env rest
    | none =>
      let (here, env) := BodyScope.inferStmt { prog, result, out } env (.refDecl x (.place p)) (.assign q e :: rest)
      here ++ inferBlock prog result out env (.assign q e :: rest)
  | s :: rest =>
    let (here, env) := BodyScope.inferStmt { prog, result, out } env s rest
    here ++ inferBlock prog result out env rest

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

/-- What inference starts the body of the function `fd` from: the type it
expects of a returned value, the `out` parameter that is the result, if
any, and the types of the parameters, of which those taken `read` or
`ref` may not change, with the structs that the declarations resolve in
their order, `resolved` (`TyEnv.resolved`). A function that returns a
reference expects its result type of the value it returns: Mojo checks a
literal against that type before checking its memory origin (#1016). -/
def FunDecl.inferStart (resolved : List Name) (fd : FunDecl) : Ty × Option Name × TyEnv :=
  let result := fd.resultOut.map (·.ty) |>.getD fd.result
  let fixed := fd.params.filter fun p => match p.ty with
    | .listIter _ (.view a) => a != .changing
    | _ => p.conv == .read || p.conv == .ref
  (result, fd.resultOut.map (·.name),
    { vars := fd.params.map fun p => (p.name, p.ty)
      origins := (fd.params.filter (·.conv == .ref)).map fun p => (p.name, .parts [⟨p.name, []⟩], .same [p.name])
      fixed := fixed.map (·.name), resolved, raises := fd.raises
      readParams := (fd.params.filter (·.conv == .read)).map (·.name) })

/-- Infers inside a function, from its parameters (`FunDecl.inferStart`).
A function that returns a reference borrows the `p^` it returns
(`borrowReturned`), found once inference has made the `^` of a value
passed by register the place itself. The hidden variables of what views
show are numbered last (`numberedViews`). -/
def inferFun (prog : Program) (resolved : List Name) (fd : FunDecl) : FunDecl :=
  let fd := FunDecl.collectionTypes prog fd
  let (result, out, env) := FunDecl.inferStart resolved fd
  let body := inferBlock prog result out env fd.body
  { fd with body := numberedViews (if fd.origin.isSome then borrowReturnedIn body else body) }

/-- Infers inside a struct's initializer, destructor and methods. -/
def inferStruct (prog : Program) (resolved : List Name) (sd : StructDecl) : StructDecl :=
  { sd with
    init := sd.init.map (inferFun prog resolved)
    deinit := sd.deinit.map (fun b => numberedViews (inferBlock prog .noneType none { vars := [("self", .struct sd.name)], resolved } b))
    methods := sd.methods.map (inferFun prog resolved) }

/-- The program `prog` with its supported overload sets under their internal
names (`renameOverloads`), then with the methods of traits
(`supplyTraitMethods`) and each comparison default (`supplyComparisons`)
supplied, so that each declaration of one name stands alone. -/
def supplied (prog : Program) : Program :=
  supplyComparisons (supplyTraitMethods (renameInits (renameOverloads prog)))

/-- Infers inside every declaration of a program (`supplied`), so that
each call of an overloaded name names the declaration it runs. The structs that the declarations
resolve in their order are found once for the program (#880). A program
with generic functions has the instances its calls name declared too
(`inferInstances`, #1333). The transfers that a call borrows become
borrowed places (`borrowProgram`, #1594). -/
def inferDeclared (prog : Program) : Program :=
  let renamed := supplied prog
  let infer := fun (p : Program) =>
    let resolved := resolvedInOrder p
    borrowProgram
      { p with structs := p.structs.map (inferStruct p resolved), funs := p.funs.map (inferFun p resolved) }
  if renamed.generics.isEmpty then infer renamed else inferInstances infer renamed instanceRounds []

/-- The program `prog` with the types of its tuples declared, and what
inference makes of it (`inferDeclared`, `inferRounds`, #1332). -/
def inferWithTuples (prog : Program) : Program × Program :=
  inferRounds inferDeclared (writtenTuples prog) roundLimit

/-- Infers inside every declaration of a program (`inferWithTuples`), and then
writes out what its calls that never return use (`withNever`). -/
def inferProgram (prog : Program) : Program := withNever (inferWithTuples prog).2

/-- The program `raw`, as parsed, before the origins in its signatures are
found: the types that a variable hides are marked (`markHidden`) and
the fields of the type `List` (`markPreludeFields`), once each type
parameter stands for its archetype (`withArchetypes`), then
`Self` is resolved, then each declaration that shadows a variable of an
enclosing block takes a name of its own (`unshadow`, #1017). -/
def unlocated (raw : Program) : Program :=
  unshadow (resolveSelf (markPreludeFields (markHidden (withArchetypes raw))))

/-- The program `raw`, as parsed, as inference starts from it: each
`type_of(e)` in a signature of the program that `unlocated` gives is replaced
by the type of `e` (`signatureTypesOf`), then the origins in each signature are
found (`declaredOrigins`, #1822). -/
def lowered (raw : Program) : Program := declaredOrigins (signatureTypesOf (unlocated raw))

/-- What `lowered` makes of the function `fd`, which is not generic, but for
each `type_of(e)` in its signature, when the
program `raw` has it beside its other declarations. -/
def loweredFun (raw : Program) (fd : FunDecl) : FunDecl :=
  let fd := FunDecl.markHidden (if raw.generics.isEmpty then fd else FunDecl.mapIn id (explicitCall raw) fd)
  let hidden := (findStruct raw "List").isSome || (findFun raw "List").isSome
  let fd := FunDecl.unshadow (if hidden then fd else FunDecl.markListFields fd)
  if FunDecl.namesPointer fd then FunDecl.origins (unlocated raw) fd else fd

/-- The program of the core calculus that the program `raw`, as parsed,
stands for: inference fills in what the program leaves open, from the
program that `lowered` gives. The parser has already
bound the builtin type names that the program's structs take
(`MojoGrimoire.Parse.parseLines`). -/
def inferRaw (raw : Program) : Program := inferProgram (lowered raw)

/-- Parses the text of a `.mojo` file into a program of the core calculus,
as `inferRaw` gives it. It does not check the constructs outside the
subset, which `MojoGrimoire.Parse.parseSubset` does. -/
def parse (source : String) : Except SyntaxError Program := do
  pure (inferRaw (withInput (← lex source) (← parseRaw source) []).1)

end MojoGrimoire.Parse
