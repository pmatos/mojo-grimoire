import MojoGrimoire.Check.Ownership
import MojoGrimoire.Elab.Dying
import MojoGrimoire.Elab.InPlace
import MojoGrimoire.Elab.Operations
import MojoGrimoire.Elab.Parts
import MojoGrimoire.Elab.Return
import MojoGrimoire.Elab.Temps

/-!
ASAP elaboration: making each destruction explicit.

Mojo destroys a value right after its last use, and elaboration makes each
point explicit. A value dies inside an expression, right after the
statement that last uses it, at the start of a branch or loop body that
does not use it, or before a function body runs for a parameter it never
uses. A `mut` parameter, `self` among them, is the caller's: it is live at
every exit, and only the value an assignment replaces dies early, as for a
local variable (#251). A field the body assigns is a value of its own, and
the value it replaces dies at its last use (#396). A call that builds a
value in place ends the old value once its operands are read
(`buildInPlace`, #309); an operation that reads the old value where it is
destroys it with the values it last uses (`storeSplit`, #252). A temporary
origin of a returned reference is a hidden local declared where it is made
(`tempBlock`, #80, #199). A moved value is not destroyed. A reference's
use is a use of every value it may point into; binding one is no use. The
destruction order is the compiler's: parameters, then a call's temporaries
the last made first, then locals the last declared first (#199, #407). A
slot that a reference returned by the operation at the top of a statement
may point into dies after the statement's other values, since the
statement reads the reference (#422).

`MojoGrimoire.Elab.Operations` elaborates expressions; this module
elaborates statements, blocks and bodies.
-/
namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The operands that the operation at the top of `e` reads where they are:
those of a call or a method call that it takes by reference, the receiver
among them, and those of an operator but `and` and `or`. -/
def topOperands (ctx : Ctx) (e : Expr) : List Expr :=
  match e with
  | .call f args => refOperands args (callModes ctx.prog f)
  | .method p m args =>
    let ms := methodModes ctx.prog ctx.env p m args.length
    refOperands (.place p :: args) (ms.1 :: ms.2)
  | .binary op a b => if op == BinOp.and || op == BinOp.or then [] else [a, b]
  | .unary _ a => [a]
  | .copy p => [.place p]
  | _ => []

/-- The slots the top operation of `e` reads where they are (`topOperands`),
including what the references its other operands return point into. -/
def topDirect (ctx : Ctx) (e : Expr) : List Place :=
  (topOperands ctx e).foldl (fun acc o => union acc (match o with
    | .place q => ctx.sl.of q
    | o => locSlots ctx.prog ctx.sl ctx.env o)) []

/-- The places among the top operands of `e`. -/
def topPlaces (ctx : Ctx) (e : Expr) : List Place :=
  (topOperands ctx e).filterMap fun
    | .place q => some q
    | _ => none

/-- The places that the top operands of `e` read where they are, each
reference among them, a variable bound with `ref` or a call that returns a
reference, replaced by the places it may point into (`refPlaces`). -/
def topReads (ctx : Ctx) (e : Expr) : List Place :=
  (topOperands ctx e).foldl (fun acc o => union acc (refPlaces ctx.prog ctx.sl ctx.env o)) []

/-- The places that the operation at the top of the elaborated `e`
destroys once it is done. -/
def topDrops : Expr → List Place
  | .withDrops _ _ early post => early ++ post
  | _ => []

/-- The slots of `d` that die before the store, in the order of `owned`,
when the top operation of `e` reads the old value of `p` where it is
(#252), directly or, for a slot, through a reference (#453); `none`
otherwise. An old whole slot or field dies in its place, and an element's
or a reference's old value dies at the store, after the rest. -/
def storeSplit (ctx : Ctx) (p : Place) (e e' : Expr) (d : List Place) : Option (List Place) :=
  let before (x : Place) :=
    if ctx.owned.contains x then d.filter (ctx.owned.takeWhile (· != x)).contains else []
  if ctx.sl.isSlot p then
    if !(topReads ctx e).any (overlaps p) then none
    else if d.contains p then some (before p)
    else if (topDrops e').contains p then some d
    else none
  else if (ctx.sl.aliases.lookup (splitPlace p).1).isNone && !splitPlace.indexed p then
    let h : Place := .var (splitPlace p).1
    if (topPlaces ctx e).any (overlaps p) then some (before h) else none
  else if (ctx.sl.of p).any (topDirect ctx e).contains then some d
  else none

/-- The value of an assignment, which destroys `ds` once it is read. -/
def beforeStore (e : Expr) : List Place → Expr
  | [] => e
  | ds => .withDrops (.withDrops e [] [] []) (outerOnly ds) [] []

/-- The owned slots that a reference that the operation at the top of `e`,
a call or a method call, returns may point into (`locSlots`), in the order
of `owned`. A `var` declaration that copies the reference's value, and an
assignment that stores it, read the reference at the statement, so these
slots die after the statement's other values (#422). A `ref` binding and
an expression statement only locate a returned reference, and `_ = e`
discards it, so they keep no slot (#523, #250). -/
def keptSlots (ctx : Ctx) : Expr → List Place
  | e@(.call ..) | e@(.method ..) =>
    ctx.owned.filter (locSlots ctx.prog ctx.sl ctx.env e).contains
  | _ => []

/-- The statements that drop the slots `d` that die at a statement, given
the slots `kept` that a reference its operation returns keeps until the
statement reads it: the others die first, then those and the slots that
hold one of them, both in the order of `owned` (#407, #422). A part that
a dying slot holds dies with it, whichever of the two it falls in (#396). -/
def dropsAfter (ctx : Ctx) (kept d : List Place) (ifPresent : Place → Bool := fun _ => false) :
    List Stmt :=
  if kept.isEmpty then drops ctx.owned d ifPresent
  else
    let d := outerOnly (ctx.owned.filter d.contains)
    let holds (q : Place) := kept.any fun k => k == q || belowPlace q k
    drops ctx.owned (d.filter fun q => !holds q) ifPresent ++
      drops ctx.owned (d.filter holds) ifPresent

/-- The elaboration of the assignment `p = e`, given the slots live after
it. The indices of `p` are evaluated first, and a slot whose last use is
one of them dies there (#306). The old value dies with the values `e` last
uses, before or at the store, unless it dies at the top of `e` too
(`storeSplit`); a whole slot's new value that is not live after the
statement dies last, with the assigned parts it holds (#252), and so does
a variable that holds an assigned part and is not live after it, with its
parts, unless it dies before the store or holds a slot that a reference
`e` returns keeps, which `dropsAfter` orders (#453). The other parts of
such a variable stay live while `e` is evaluated, so that it dies whole,
even when they are a parameter's (#453). -/
def elabAssign (ctx : Ctx) (p : Place) (e : Expr) (after : List Place) : List Stmt :=
  let sl := ctx.sl
  let target := if sl.isSlot p then sl.above p else sl.of p
  let x := (splitPlace p).1
  let held := if target.isEmpty || after.any (fun r => (splitPlace r).1 == x) then [] else
    (sl.partsUnder x).filter fun r => r != p && !belowPlace p r
  let live := union (union (diff after (if sl.isSlot p then sl.defines p else [])) target) held
  let late := match p with | .index q _ => placeTyOf ctx.prog ctx.env q == some .int | _ => false
  let (q, pending) := elabPlace ctx p (union after (uses sl e)) late
  let e' := elabExpr ctx true e live
  let gone := e'.dropped ++ consumedIn ctx e ++ consumedIndex ctx p ++ placeDrops q
  let out := buildInPlace ctx q e e'.out
  let dead := union (diff (dying sl (.assign p e) gone after)
    (retained sl ctx.mustWrite after (.assign p e))) pending
  let d := ctx.owned.filter (diff e'.uses (union (moves sl e) (union gone live))).contains
  let guarded := (union pending (partlyMoved ctx (.assign p e))).contains
  match (storeSplit ctx p e e'.out d).map (diff · (locSlots ctx.prog sl ctx.env e)) with
  | none => .assign q out :: dropsAfter ctx (keptSlots ctx e) dead guarded
  | some pre =>
    let kept := keptSlots ctx e
    let holders := (outerOnly dead).filter fun r =>
      r != p && underAny [r] p && !underAny pre r && !kept.any fun k => k == r || belowPlace r k
    .assign q (beforeStore out pre) ::
      (dropsAfter ctx kept (dead.filter fun r => !underAny (p :: pre ++ holders) r) guarded ++
        drops ctx.owned ((outerOnly dead).filter fun r => r == p || holders.contains r)
          fun r => r != p && guarded r)

mutual
/-- Elaborates the statement `s`, given the slots live after it, and gives
the slots live before it (`liveStmt`) with the elaborated statements. An
`if` takes the slots live before it from its elaborated branches, and a
loop computes them once, for its body and for the block around it, so
neither walks its blocks again to find them (#304). What dies at it, given
what its expressions destroy or consume, dies right after it. The value an
assignment replaces is not live after its expression; a discarded value
dies after what its operation last uses (#191, #250), the value of the
typed discard `_: T = e` too, which declares no slot (#401). -/
def elabStmtLive (ctx : Ctx) (s : Stmt) (after : List Place) : List Place × List Stmt :=
  let sl := ctx.sl
  let here (out : List Stmt) : List Place × List Stmt := (liveStmt ctx.prog sl ctx.env s after, out)
  let rest (s' : Stmt) (inner : List Place) (kept : List Place := []) : List Place × List Stmt :=
    here (s' :: dropsAfter ctx kept (diff (dying sl s inner after) (retained sl ctx.mustWrite after s))
      (partlyMoved ctx s).contains)
  match s with
  | .ifElse c a b =>
    let yes := elabBlockLive ctx a after
    let no := elabBlockLive ctx b after
    let branches := union yes.1 no.1
    let c' := elabExpr ctx true c branches
    let held := heldBy sl (union (diff branches yes.1) (diff branches no.1)) []
    let avail := diff (diff (union c'.uses (union branches held)) (moves sl c))
      (c'.dropped ++ consumedIn ctx c)
    let live := union (uses sl c) branches
    (union live (heldBy sl (union (diff live yes.1) (diff live no.1)) []), [.ifElse c'.out
      (drops ctx.owned (diff avail yes.1) (fun _ => true) ++ yes.2)
      (drops ctx.owned (diff avail no.1) (fun _ => true) ++ no.2)])
  | .whileLoop c body =>
    let entry := liveStmt ctx.prog sl ctx.env (.whileLoop c body) after
    let head := diff entry (tempsIn c)
    let loop := elabBlockLive ctx body head
    -- Read a returned Boolean reference before either loop edge releases its origins.
    let origins := locSlots ctx.prog sl ctx.env c
    let c' := elabExpr ctx false c (union origins (union loop.1 after))
    let gone := c'.dropped ++ consumedIn ctx c
    let avail := (diff (diff (union head origins) (moves sl c)) gone).filter (!underAny gone ·)
    (entry, .whileLoop c'.out (drops ctx.owned (diff avail loop.1) (fun _ => true) ++ loop.2) ::
      drops ctx.owned (diff avail after) (fun _ => true))
  | .ret value => here [.ret (value.map (elabReturn ctx))]
  | .pass => here [.pass]
  | .drop p => here [.drop p]
  | .dropIfPresent p => here [.dropIfPresent p]
  | .decl x t init =>
    let init' := init.map (elabExpr ctx (x != "_") · after)
    rest (.decl x t (init'.map (·.out)))
      ((init'.map (·.dropped)).getD [] ++ (init.map (consumedIn ctx)).getD [])
      (if x == "_" then [] else (init.map (keptSlots ctx)).getD [])
  | .refDecl x e =>
    let e' := elabExpr ctx true e after
    rest (.refDecl x e'.out) (e'.dropped ++ consumedIn ctx e)
  | .assign p e => here (elabAssign ctx p e after)
  | .expr e =>
    let e' := elabExpr ctx true e after
    rest (.expr e'.out) (e'.dropped ++ consumedIn ctx e)
  | .discard e =>
    let e' := elabExpr ctx false e after
    rest (.discard e'.out) (e'.dropped ++ consumedIn ctx e)
  | .print args =>
    let args' := elabPrintArgs ctx args after
    rest (.print args') (droppedList args' ++ consumedList ctx args)

/-- Whether the statement is a declaration without an initializer, which
elaborates to itself: its value is filled in later. -/
def bareDecl : Stmt → Bool
  | .decl _ _ none => true
  | _ => false

/-- The slots live on entry and the elaborated block. -/
def elabBlockLive (ctx : Ctx) (b : List Stmt) (after : List Place) : List Place × List Stmt :=
  match b with
  | [] => (after, [])
  | s :: rest =>
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    let tail := elabBlockLive { ctx with sl, env } rest after
    let must := mustWriteBlock sl rest ctx.mustWrite
    let here := elabStmtLive { ctx with mustWrite := must } s tail.1
    (here.1, (if bareDecl s then [s] else here.2) ++ tail.2)
end

/-- Elaborates the statement `s` given the slots live after it. -/
def elabStmt (ctx : Ctx) (s : Stmt) (after : List Place) : List Stmt :=
  (elabStmtLive ctx s after).2

/-- The statements that `elabStmtLive` gives are `elabStmt`'s. -/
theorem elabStmtLive_snd (ctx : Ctx) (s : Stmt) (after : List Place) :
    (elabStmtLive ctx s after).2 = elabStmt ctx s after := rfl

/-- Elaborates the block `b` given the slots live after it. -/
def elabBlock (ctx : Ctx) (b : List Stmt) (after : List Place) : List Stmt :=
  (elabBlockLive ctx b after).2

/-- Elaborates a function body. `params` are the slots the function owns on
entry, in the order they die; those the body never uses before it defines
them are dropped before it runs. Each owned slot is followed by its
assigned parts, and a part of a parameter the function does not own, such
as `self` in an initializer, is owned for its own destruction alone and
dies first. Those parts and the assigned parts of the parameters die with
the parameters, before a call's temporaries (#453). The slots the caller
reads (`Slots.kept`) are live once it ends; the locals die after them,
the last declared first. The assigned
parts `entry` of the parameters that hold a value on entry die before the
body runs when it replaces them before any use (#396). -/
def elabBody (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place := []) : List Stmt :=
  let declared := union params (declaredBlock body).reverse
  let owned := declared.flatMap fun p => p :: sl.partsUnder (splitPlace p).1
  let orphans := sl.parts.filter fun q =>
    !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
  let owned := orphans ++ owned
  let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsUnder (splitPlace p).1
  let block := elabBlockLive ⟨prog, sl, owned, env, paramsAndParts, false, []⟩ body sl.kept
  drops owned (diff (params ++ entry) block.1) ++ block.2

/-- The slots of the `var` and `mut` parameters among `params` whose values
are dropped. A `mut` parameter is the caller's, which it reads once the
function returns, so it lives until then, but where an assignment replaces
it: its old value dies at its last use, as a local variable's does
(#251). -/
def ownedParams (params : List Param) : List Place := paramSlots [.owned, .mutable] params

/-- The types of the parameters `params`. -/
def paramEnv (params : List Param) : TyEnv := params.map fun prm => (prm.name, prm.ty)

/-- The slots of an `out` parameter that is the function's result and whose
value is dropped: an assignment to it, or a `return e`, replaces a value
that dies there. The `self` of an initializer is no such slot. -/
def outResult (fd : FunDecl) : List Place :=
  match fd.resultOut with
  | none => []
  | some p => paramSlots [.out] [p]

/-- A function with no `out` result has none of those slots. -/
theorem outResult_nil {fd : FunDecl} (h : fd.resultOut = none) : outResult fd = [] := by
  simp [outResult, h]

/-- The body `b` without the entry drop of the `out` result `r`: that slot
holds an uninitialized blank on entry, which is no value to destroy. -/
def skipEntry (r : Name) : List Stmt → List Stmt
  | .drop (.var x) :: rest =>
    if x == r then skipEntry r rest else .drop (.var x) :: skipEntry r rest
  | b => b

/-- Elaborates a function, method or initializer. An `out` result is the
caller's, like a `mut` parameter. A `deinit` parameter of a method dies
field by field, each field a slot of its own, and the fields of one such
parameter that die at one operation die in the order it reads them (#842). -/
def elabFun (prog : Program) (fd : FunDecl) : FunDecl :=
  let env := paramEnv fd.params
  let dying := dyingParams prog fd.params
  let parts := keptParts dying (assignedParts prog env fd.params fd.body)
  let body := (tempBlock prog env 0 fd.body).1
  let slots := slotsOf dying parts fd.params
  let out := outResult fd
  let kept := slots.kept ++ out ++ paramParts [.out] fd.params parts
  let elaborated := elabBody prog { slots with kept } env
    (ownedSlots prog fd.params ++ out) body (paramParts [.owned, .mutable] fd.params parts)
  let ordered := if dying.isEmpty then elaborated else
    let refFns := prog.funs.filterMap fun g => g.origin.map fun _ => g.name
    readBlock ⟨dying.map (·.1), refFns, refsBlock refFns [] elaborated⟩ [] elaborated
  { fd with body := match fd.resultOut with
      | some p => skipEntry p.name ordered
      | none => ordered }

/-- Elaborates the body of the `__deinit__` of the struct `sd`: each field
is a slot of its own, and those whose values are dropped are owned. -/
def elabDeinit (prog : Program) (sd : StructDecl) (body : List Stmt) : List Stmt :=
  let self : Param := ⟨.deinit, "self", .struct sd.name⟩
  let body := (tempBlock prog (paramEnv [self]) 0 body).1
  elabBody prog (slotsOf [("self", sd.fields.map (·.1))] [] [self]) (paramEnv [self])
    ((sd.fields.filter (needsDrop ·.2)).map (.field (.var "self") ·.1)) body

/-- Elaborates a struct: its initializer, destructor and methods. -/
def elabStruct (prog : Program) (sd : StructDecl) : StructDecl :=
  { sd with
    init := sd.init.map (elabFun prog)
    deinit := sd.deinit.map (elabDeinit prog sd)
    methods := sd.methods.map (elabFun prog) }

/-- Elaborates a program. It expects a program that the checker accepts and
that holds no `drop`. -/
def elabProgram (prog : Program) : Program :=
  { prog with structs := prog.structs.map (elabStruct prog), funs := prog.funs.map (elabFun prog) }

end MojoGrimoire.Elab
