import MojoGrimoire.Core.Slice
import MojoGrimoire.Elab.Operations

/-!
The temporaries that a returned reference may point into (#80).

A call that returns a reference may take a temporary as an origin
argument: an argument that is neither a place nor a call that returns a
reference, such as `T(1)` in `same(T(1))`, or a place through an integer
lane or a range element (#222, #239). Mojo keeps such a temporary
alive as it would an unnamed local variable declared where the argument is
evaluated: until the last use of the reference that points into it. It
then destroys it with the other values that die there, as the one declared
last, but when that last use is the call in whose arguments it is made: it
then dies with that call's temporaries, the last made first (#199).

Elaboration gives each such temporary a hidden
variable of its own (`tempName`), declared with no value right before its
statement, in the same block, and replaces the argument with
`Expr.temp`, which moves the value into it. A statement declares its
hidden variables in the order its temporaries are made, those inside an
argument before the argument's own. Liveness and the drops then treat each
one as a local variable, and a use of a reference into it as a use of it
(`MojoGrimoire.Elab.locSlots`). An index owns its temporary origins until it reads them.
An assignment to an integer element reads the final index after its
right-hand side (#127).
The indices of a place are elaborated before the place is read, so an
ordinary local whose last use is in one dies there, as the compiler
destroys it (#377). A subscript that Mojo reads late (#191) is a temporary
origin too: its hidden variable is filled when its getter is read, once
the arguments after it are evaluated, and so it is declared after theirs
and dies before them (#378).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the place is an integer lane or range element, both
temporaries without an origin in the base (#127, #222, #239). -/
def intElemPlace (prog : Program) (env : TyEnv) : Place → Bool
  | .index q _ => (placeTyOf prog env q).any computedElement
  | _ => false

/-- Whether the origin argument `e` is a temporary that gets a hidden
variable: an integer lane or range element, or neither a place nor a
call of a function or a method that returns a reference. A subscript that
Mojo reads late is one too: its getter fills the variable when the operand
is read (#378). -/
def isTempArg (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .place p => intElemPlace prog env p
  | .call _ _ => !(refCallee prog env e).any (·.1.origin.isSome)
  | e => !(refCallee prog env e).any (·.1.origin.isSome)

/-- For each parameter among `params`, the type of a temporary passed to
it that gets a hidden variable: the parameter's own, when the origin `os`
names it and it is not passed `var`, which takes its argument in place.
This keeps even a scalar referent alive until its last use. -/
def tempParams (os : List Name) (params : List Param) : List (Option Ty) :=
  params.map fun prm => if os.contains prm.name && prm.conv != .owned then some prm.ty else none

/-- The type of the value of `e`, which a declaration calls `t`: the origins in
the type of a pointer are those of `e`, since the parameters of a callee have
no meaning where it is called (#1822). -/
def givenTy (prog : Program) (env : TyEnv) (t : Ty) (e : Expr) : Ty :=
  if holdsPointer t then
    (exprTyAt prog (fun x => (env.lookup x).map (⟨·, .parts [⟨x, []⟩], .changing⟩)) e).getD t
  else t

/-- The type of the value that the call `e` gives, when a member is taken
from it: a call of a function or a method that returns a value, but for a
search of a list, whose result is fresh storage of its own, or a literal
that a view shows (#1225). -/
def valueRootTy (prog : Program) (env : TyEnv) (e : Expr) : Option Ty :=
  match e with
  | .call .. | .method .. => (refCallee prog env e).bind fun (sig, _) =>
    let search := match e with
      | .method p m _ => searchResult (placeTyOf prog env p) m
      | _ => false
    if sig.origin.isNone && !search then
      some (givenTy prog env sig.result e)
    else none
  | .copy p => placeTyOf prog env p
  | .list t _ => some t
  | _ => none

/-- The temporaries made so far in a statement: the number of the next one,
and the number and type of each, the last made first. -/
abbrev Temps := Nat × List (Nat × Ty)

/-- The argument `a`, elaborated inside as `a'`, passed to a parameter
for which `tempParams` gives `o`: a temporary of the type `t` (`givenTy`) when `o` is
`some t` and `a` is one (`isTempArg`), and else `a'` itself. -/
def wrapTemp (prog : Program) (env : TyEnv) (o : Option Ty) (a a' : Expr) (acc : Temps) :
    Expr × Temps :=
  match o with
  | some t =>
    if isTempArg prog env a then (.temp (tempName acc.1) a', (acc.1 + 1, (acc.1, givenTy prog env t a) :: acc.2))
    else (a', acc)
  | none => (a', acc)

/-- Names, in operand order, the hidden variables of the subscripts read
late among the arguments `es`, whose getters Mojo calls only once the
arguments after them are evaluated; `es'` are their elaborated forms. -/
def wrapLateGetters (prog : Program) (env : TyEnv) (ps : List (Option Ty)) (acc : Temps) :
    List Expr → List Expr → List Expr × Temps
  | a :: as, e' :: es' =>
    if isGetter prog a then
      let w := wrapTemp prog env ps.head?.join a e' acc
      let r := wrapLateGetters prog env ps.tail w.2 as es'
      (w.1 :: r.1, r.2)
    else
      let r := wrapLateGetters prog env ps.tail acc as es'
      (e' :: r.1, r.2)
  | [], es' => (es', acc)
  | es, [] => (es, acc)

/-- No parameter of an origin is named, as in a call whose signature has no
origin: naming the subscripts read late changes nothing. -/
theorem wrapLateGetters_nil (prog : Program) (env : TyEnv) :
    ∀ (acc : Temps) (es es' : List Expr), es.length = es'.length →
      wrapLateGetters prog env [] acc es es' = (es', acc)
  | acc, [], [], _ => rfl
  | acc, [], _ :: _, same => by simp at same
  | acc, _ :: _, [], same => by simp at same
  | acc, a :: as, e' :: es', same => by
    simp only [wrapLateGetters]
    have ih := wrapLateGetters_nil prog env acc as es' (by simpa using same)
    split <;> simp [wrapTemp, ih]

/-- The temporaries `acc` once a call with the elaborated arguments `args`,
whose turns are `turns`, is made: the list that a view of a literal shows is
made after every argument is evaluated, parameter by parameter, so it is the
last made (#1225). -/
def shownLast (turns : List Nat) (args : List Expr) (acc : Temps) : Temps :=
  let late := (Core.inTurn turns args).filterMap literalShown
  let isLate := fun x (d : Nat × Ty) => tempName d.1 == x
  (acc.1, late.reverse.flatMap (fun x => acc.2.filter (isLate x)) ++
    acc.2.filter fun d => !late.any (isLate · d))

mutual
/-- Names the temporary origin arguments in the expression `e`, in the
order Mojo evaluates them, including those in its indices. -/
def tempExpr (prog : Program) (env : TyEnv) (acc : Temps) (e : Expr) : Expr × Temps :=
  let ps := match refCallee prog env e with
    | some (⟨_, params, _, some os, _⟩, _) => tempParams (originRoots os) params
    | _ => []
  match e with
  | .call f args =>
    let r := tempArgs prog env ps acc args
    let l := wrapLateGetters prog env ps r.2 args r.1
    (.call f l.1, shownLast (calleeTurns f).1 l.1 l.2)
  | .method p m args =>
    let q := tempPlace prog env acc p
    let r := tempArgs prog env ps q.2 args
    let l := wrapLateGetters prog env ps r.2 args r.1
    (.method q.1 m l.1, shownLast (calleeTurns m).1 l.1 l.2)
  | .unary op a => let r := tempExpr prog env acc a; (.unary op r.1, r.2)
  | .binary op a b =>
    let r := tempExpr prog env acc a
    let s := tempExpr prog env r.2 b
    (.binary op r.1 s.1, s.2)
  | .list t es => let r := tempArgs prog env [] acc es; (.list t r.1, r.2)
  | .listInit u es => let r := tempArgs prog env [] acc es; (.listInit u r.1, r.2)
  | .withDrops e pre early post =>
    let r := tempExpr prog env acc e; (.withDrops r.1 pre early post, r.2)
  | .temp x e => let r := tempExpr prog env acc e; (.temp x r.1, r.2)
  | .place p => let q := tempPlace prog env acc p; (.place q.1, q.2)
  | .transfer p => let q := tempPlace prog env acc p; (.transfer q.1, q.2)
  | .copy p => let q := tempPlace prog env acc p; (.copy q.1, q.2)
  | e@(.int _) | e@(.num _) | e@(.bool _) | e@(.str _) => (e, acc)
  | .funRef f => (.funRef f, acc)
  | .callValue t c args =>
    let q := tempExpr prog env acc c
    let r := tempArgs prog env [] q.2 args
    let l := wrapLateGetters prog env [] r.2 args r.1
    (.callValue t q.1 l.1, l.2)

/-- Names the temporary origins of each index as it is evaluated. -/
def tempPlace (prog : Program) (env : TyEnv) (acc : Temps) : Place → Place × Temps
  | .var x => (.var x, acc)
  | .field p f => let q := tempPlace prog env acc p; (.field q.1 f, q.2)
  | .transferred p => let q := tempPlace prog env acc p; (.transferred q.1, q.2)
  | .deref x e =>
    let r := tempExpr prog env acc e
    match valueRootTy prog env r.1 with
    | some t => (.deref x (.temp (tempName r.2.1) r.1), (r.2.1 + 1, (r.2.1, t) :: r.2.2))
    | none => (.deref x r.1, r.2)
  | .index p i =>
    let q := tempPlace prog env acc p
    let r := tempExpr prog env q.2 i
    (.index q.1 r.1, r.2)

/-- Names the temporaries in the arguments `es`, passed to the parameters
for which `tempParams` gives `ps`, leaving the hidden variables of the
subscripts read late to `wrapLateGetters`, which makes them once the
arguments after them are evaluated (#378). -/
def tempArgs (prog : Program) (env : TyEnv) (ps : List (Option Ty)) (acc : Temps) :
    List Expr → List Expr × Temps
  | [] => ([], acc)
  | a :: es =>
    let r := tempExpr prog env acc a
    if isGetter prog a then
      let s := tempArgs prog env ps.tail r.2 es
      (r.1 :: s.1, s.2)
    else
      let w := wrapTemp prog env ps.head?.join a r.1 r.2
      let s := tempArgs prog env ps.tail w.2 es
      (w.1 :: s.1, s.2)
end

/-- The declarations, with no value, of the hidden variables of the
temporaries `ds`, the last made first, in the order they are made. -/
def tempDecls (ds : List (Nat × Ty)) : List Stmt :=
  (ds.map fun (k, t) => .decl (tempName k) t none).reverse

/-- The statement `s'`, whose temporaries are `acc`, after the
declarations of their hidden variables, and the number of the next one. -/
def withTemps (s' : Stmt) (acc : Temps) : List Stmt × Nat :=
  (tempDecls acc.2 ++ [s'], acc.1)

mutual
/-- Names the temporaries of the statement `s`, the first numbered `k`, in
the variables `env`: those of its expressions are declared before it, and
those of the blocks it holds inside them. -/
def tempStmt (prog : Program) (env : TyEnv) (k : Nat) : Stmt → List Stmt × Nat
  | .decl x t (some e) => let r := tempExpr prog env (k, []) e; withTemps (.decl x t (some r.1)) r.2
  | .refDecl x e => let r := tempExpr prog env (k, []) e; withTemps (.refDecl x r.1) r.2
  | .assign p e =>
    let q := tempPlace prog env (k, []) p
    let r := tempExpr prog env q.2 e
    withTemps (.assign q.1 r.1) r.2
  | .expr e => let r := tempExpr prog env (k, []) e; withTemps (.expr r.1) r.2
  | .discard e => let r := tempExpr prog env (k, []) e; withTemps (.discard r.1) r.2
  | .print args => let r := tempArgs prog env [] (k, []) args; withTemps (.print r.1) r.2
  | .ret (some e) => let r := tempExpr prog env (k, []) e; withTemps (.ret (some r.1)) r.2
  | .ifElse c a b =>
    let r := tempExpr prog env (k, []) c
    let ra := tempBlock prog env r.2.1 a
    let rb := tempBlock prog env ra.2 b
    (tempDecls r.2.2 ++ [.ifElse r.1 ra.1 rb.1], rb.2)
  | .whileLoop c body =>
    let r := tempExpr prog env (k, []) c
    let rb := tempBlock prog env r.2.1 body
    (tempDecls r.2.2 ++ [.whileLoop r.1 rb.1], rb.2)
  | .decl x t none => ([.decl x t none], k)
  | .ret none => ([.ret none], k)
  | .pass => ([.pass], k)
  | .loopExit x => ([.loopExit x], k)
  | .drop p => ([.drop p], k)
  | .dropIfPresent p => ([.dropIfPresent p], k)

/-- Names the temporaries of the block `b`, the first numbered `k`, in the
variables `env`. -/
def tempBlock (prog : Program) (env : TyEnv) (k : Nat) : List Stmt → List Stmt × Nat
  | [] => ([], k)
  | s :: rest =>
    let r := tempStmt prog env k s
    let q := tempBlock prog (scopeAfter prog { fieldwise := [], parts := [], aliases := [], binds := [], targets := [], kept := [] } env s).2 r.2 rest
    (r.1 ++ q.1, q.2)
end

end MojoGrimoire.Elab
