import MojoGrimoire.Parse.PreludeFields
import MojoGrimoire.Parse.InferUnpack
import MojoGrimoire.Parse.Overloads
import MojoGrimoire.Parse.Shadows
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.BorrowedArgs
import MojoGrimoire.Parse.TupleTypes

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

/-- Resolve a destination in its own scope, then expand a write into a
read, late through a setter (`lateStore`), and a write. Each saved index
sees the preceding bindings. -/
def bindTargets (prog : Program) (result : Ty) (env : TyEnv) (s : Stmt) : Option (List Stmt × TyEnv) := do
  let (bindings, store, late) ← bindTarget prog env s
  let (rev, final) := (bindings ++ [store]).foldl (init := ([], env)) fun (ss, scope) st =>
    let (st', scope') := inferSimpleStmt prog result scope st
    (st' :: ss, scope')
  return ((rev.modifyHead late).reverse, final)

mutual
/-- Infer the statement and any nested blocks in the enclosing scope. -/
def inferStmt (prog : Program) (result : Ty) (out : Option Name) (env : TyEnv) :
    Stmt → Stmt × TyEnv
  | .ifElse c a b =>
    (.ifElse (inferCond prog env c) (inferBlock prog result out env a)
      (inferBlock prog result out env b), env)
  | .whileLoop c body =>
    (.whileLoop (inferCond prog env c) (inferBlock prog result out env body), env)
  | s => inferSimpleStmt prog result env s

/-- Infers inside the statements of a block, in order. In a function whose
`out` parameter `out` is the result, `return e` initializes it with `e`,
which the model reads as the assignment to it and then a bare `return`; a
`return` of its bare source name is left for validation to reject,
even if a declaration in that block shadows it. A `for`, whichever its
binding (`LoopBinding`), snapshots its
bounds in a fresh cursor before the first test. Every iteration advances
the cursor before the user body, so a `continue` reaches the next value.
Each cursor increases the number of names in scope, keeping nested and
successive loops distinct (#1029). -/
def inferBlock (prog : Program) (result : Ty) (out : Option Name) (env : TyEnv) :
    List Stmt → List Stmt
  | [] => []
  | s@(.whileLoop (.call f [source]) (.decl x _ none :: body)) :: rest =>
    match loopBinding? f with
    | some b =>
      let (source, t) := inferExpr prog env .unknown source
      let t := t.getD .unknown
      let (x, b) := if isUnpacked x then env.loopTuple prog x source t b else (x, b)
      let loop := env.forLoop prog x source t (env.refResult prog source) b
      let wrong := if isUnpacked x then loopMisfit prog loop.inner x body else []
      loop.setup ++ (.whileLoop loop.more
        (loop.next ++ wrong ++ inferBlock prog result out loop.inner body) ::
        inferBlock prog result out loop.outer rest)
    | none =>
      match inferUnpack prog result env s rest <|> bindTargets prog result env s with
      | some (here, env') => here ++ inferBlock prog result out env' rest
      | none =>
        let (s', env') := inferStmt prog result out env s
        s' :: inferBlock prog result out env' rest
  | .ret (some e) :: rest =>
    match out with
    | some r =>
      let e' := standing prog result e (inferExpr prog env result e).1
      let namesOut := match e with
        | .place (.var x) => bindsSourceName r x
        | _ => false
      if namesOut then .ret (some e') :: inferBlock prog result out env rest
      else .assign (.var r) e' :: .ret none :: inferBlock prog result out env rest
    | none => .ret (some (standing prog result e (inferExpr prog env result e).1)) ::
        inferBlock prog result out env rest
  | s :: rest =>
    match inferUnpack prog result env s rest <|> bindTargets prog result env s with
    | some (here, env') => here ++ inferBlock prog result out env' rest
    | none =>
      let (s', env') := inferStmt prog result out env s
      s' :: inferBlock prog result out env' rest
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
  let fixed := fd.params.filter fun p => p.conv == .read || p.conv == .ref
  (result, fd.resultOut.map (·.name),
    { vars := fd.params.map fun p => (p.name, p.ty), fixed := fixed.map (·.name), resolved })

/-- Infers inside a function, from its parameters (`FunDecl.inferStart`).
A function that returns a reference borrows the `p^` it returns
(`borrowReturned`), found once inference has made the `^` of a value
passed by register the place itself. -/
def inferFun (prog : Program) (resolved : List Name) (fd : FunDecl) : FunDecl :=
  let fd := FunDecl.collectionTypes prog fd
  let (result, out, env) := FunDecl.inferStart resolved fd
  let body := inferBlock prog result out env fd.body
  { fd with body := if fd.origin.isSome then borrowReturnedIn body else body }

/-- Infers inside a struct's initializer, destructor and methods. -/
def inferStruct (prog : Program) (resolved : List Name) (sd : StructDecl) : StructDecl :=
  { sd with
    init := sd.init.map (inferFun prog resolved)
    deinit := sd.deinit.map (fun b => inferBlock prog .noneType none { vars := [("self", .struct sd.name)], resolved } b)
    methods := sd.methods.map (inferFun prog resolved) }

/-- Infers inside every declaration of a program, whose supported overload
sets it first puts under their internal names (`renameOverloads`), then
supplying the methods of traits (`supplyTraitMethods`) and each
comparison default (`supplyComparisons`), so that
each declaration of one name stands alone and each call of an overloaded
name names the declaration it runs. The structs that the declarations
resolve in their order are found once for the program (#880). A program
with generic functions has the instances its calls name declared too
(`inferInstances`, #1333). The transfers that a call borrows become
borrowed places (`borrowProgram`, #1594). -/
def inferDeclared (prog : Program) : Program :=
  let renamed := supplyComparisons (supplyTraitMethods (renameOverloads prog))
  let infer := fun (p : Program) =>
    let resolved := resolvedInOrder p
    borrowProgram
      { p with structs := p.structs.map (inferStruct p resolved), funs := p.funs.map (inferFun p resolved) }
  if renamed.generics.isEmpty then infer renamed else inferInstances infer renamed instanceRounds []

/-- The program `prog` with the types of its tuples declared, and what
inference makes of it (`inferDeclared`, `inferTuples`, #1332). -/
def inferWithTuples (prog : Program) : Program × Program :=
  inferTuples inferDeclared (writtenTuples prog) tupleRounds

/-- Infers inside every declaration of a program (`inferWithTuples`). -/
def inferProgram (prog : Program) : Program := (inferWithTuples prog).2

/-- The program of the core calculus that the program `raw`, as parsed,
stands for: the types that a variable hides are marked (`markHidden`) and
the fields of the type `List` (`markPreludeFields`), once each type
parameter stands for its archetype (`withArchetypes`), then
`Self` is resolved, then each declaration that shadows a variable of an
enclosing block takes a name of its own (`unshadow`, #1017), then
inference fills in what the program leaves open. The parser has already
bound the builtin type names that the program's structs take
(`MojoGrimoire.Parse.parseLines`). -/
def inferRaw (raw : Program) : Program :=
  inferProgram (unshadow (resolveSelf (markPreludeFields (markHidden (withArchetypes raw)))))

/-- Parses the text of a `.mojo` file into a program of the core calculus,
as `inferRaw` gives it. It does not check the constructs outside the
subset, which `MojoGrimoire.Parse.parseSubset` does. -/
def parse (source : String) : Except SyntaxError Program := do
  pure (inferRaw (← parseRaw source))

end MojoGrimoire.Parse
