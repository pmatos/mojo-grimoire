import MojoGrimoire.Elab.BlockPass
import MojoGrimoire.Elab.IndexedBlock
import MojoGrimoire.Elab.ReadOrder
import MojoGrimoire.Elab.LiveHeld
import MojoGrimoire.Elab.Mark
import MojoGrimoire.Elab.KeepTemps
import MojoGrimoire.Elab.RaisedEnds
import MojoGrimoire.Elab.CapturedNames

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
(`namedTemps`, #80, #199). A moved value is not destroyed. A reference's
use is a use of every value it may point into. Binding a reference to a bare
variable or a field merely locates it, but a subscript or transfer on the
way is a use. Parameters die first, then a call's temporaries the last
made first, then locals the last declared first (#199, #407). A
slot that a reference returned by the operation at the top of a statement
may point into dies after the statement's other values, since the
statement reads the reference (#422).

`MojoGrimoire.Elab.Operations` elaborates expressions,
`MojoGrimoire.Elab.Assign` assignments and `MojoGrimoire.Elab.Statements`
statements and blocks; this module elaborates bodies. A body is elaborated
from the summaries of its liveness (`MojoGrimoire.Elab.LiveTree`), which give
the slots live before each loop without walking its body again (#811), and
from what the rest of each block assigns on every path, found in one pass
over the body (`MojoGrimoire.Elab.BlockPass`, #971).
-/
namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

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
body runs when it replaces them before any use (#396). The value of a pending
`return` dies before them all (#1460). Each loop binds its
own `break` and `continue` destinations. Every body is elaborated from
its summaries (`elabBlockTree`, #990), with the same statements as
`elabBlockLive` (`elabBody_live`). -/
def elabBody (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place := []) : List Stmt :=
  let declared := union params (declaredBlock body).reverse
  let owned := declared.flatMap fun p => p :: sl.partsIn p
  let orphans := sl.parts.filter fun q =>
    !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
  let owned := sl.result ++ orphans ++ owned
  let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsIn p
  let ctx : Ctx := ⟨prog, sl, owned, env, paramsAndParts, false, [], false, declaredAgain body, false⟩
  let block := elabBlockTree ctx body (treeBlock prog sl env body) sl.kept
  drops owned (diff (params ++ entry) block.1) ++ block.2.1

/-- Seed the full body scope, including the result, before building
the trees. A leading loop inherits the incoming scope. The traversal
shares that seed with the summaries.
Only ownership and live work are counted here. -/
def BlockPlan.body (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (b : List Stmt) (entry : List Place) : Counted (List Stmt) :=
  let sl := sl.indexed env
  let slots := BlockPlan.order sl params b
  let ctx : Ctx := ⟨prog, sl, slots.value.1, env, slots.value.2.1, false, [], false, slots.value.2.2, false⟩
  let ts := treeBlock prog sl env b
  let ws := LaterWrites.block sl (Counted.contains ctx.mustWrite) b
  let r := BlockPlan.prepared ctx b ts ws.trees sl.kept
  ⟨drops ctx.owned (diff (params ++ entry) r.value.1) ++ r.value.2, slots.work + r.work⟩

theorem BlockPlan.body_eq (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (b : List Stmt) (entry : List Place) :
    (BlockPlan.body prog sl env params b entry).value = elabBody prog sl env params b entry := by
  simp only [BlockPlan.body, Slots.indexed_eq, BlockPlan.order_eq, BlockPlan.prepared_eq, elabBody,
    elabBlockTree_eq_pass, elabBlockPass]

def elabBodyIndexed (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) : List Stmt :=
  (BlockPlan.body prog sl env params body entry).value

@[csimp] theorem elabBody_eq_indexed : @elabBody = @elabBodyIndexed := by
  funext prog sl env params body entry
  exact (BlockPlan.body_eq prog sl env params body entry).symm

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

/-- The slot of the value that a `return` of the function gives, while the
cleanups on its way run, when values of its type are destroyed (#1460). -/
def resultSlot (fd : FunDecl) : List Place :=
  if fd.origin.isNone && fd.resultOut.isNone && needsDrop fd.result then [.var resultName] else []

/-- A function with no `out` result has none of those slots. -/
theorem outResult_nil {fd : FunDecl} (h : fd.resultOut = none) : outResult fd = [] := by
  simp [outResult, h]

/-- Omit the blank `out` result from the entry drops. These can include
fields as well as whole parameters. Keep their order, and stop at the
body so that a later assignment still drops the value it replaces (#1193). -/
def skipEntry (r : Name) : List Stmt → List Stmt
  | .drop p :: rest =>
    if p == .var r then skipEntry r rest else .drop p :: skipEntry r rest
  | b => b

/-- Of the drops `ps` that a body starts with, only those of the result's own
slot go. The others stay, in their order. -/
theorem skipEntry_drops (r : Name) (ps : List Place) (b : List Stmt) :
    skipEntry r (ps.map .drop ++ b) =
      (ps.filter fun | .var x => x != r | _ => true).map .drop ++ skipEntry r b := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | var x => by_cases h : x = r <;> simp [skipEntry, h, ih]
    | field q f => simp [skipEntry, ih]
    | index q i => simp [skipEntry, ih]
    | transferred q => simp [skipEntry, ih]
    | deref x e => simp [skipEntry, ih]

/-- The parameters of `fd` in the order of the text. A copy of a function for some number of arguments has
those that stand for `*xs` first (`packFirst`), where the declaration, which the program keeps, has them in
their place. -/
def writtenParams (prog : Program) (fd : FunDecl) : List Param :=
  if !fd.params.any (standsForPack ·.name) || !fd.name.contains '*' then fd.params else
    let base := (fd.name.takeWhile (· != '*')).toString
    let others (ps : List Param) := ps.filter fun p => !standsForPack p.name
    let same (d : FunDecl) := d.name == base && d.params.any (standsForPack ·.name) &&
      (others d.params).map (·.name) == (others fd.params).map (·.name) &&
      ((d.params.head?.filter (·.name == "self")).all fun self => fd.params.head? == some self)
    match (prog.funs ++ prog.structs.flatMap (·.methods)).find? same with
    | some d => packWritten (·.name) (d.params.takeWhile fun p => !standsForPack p.name).length fd.params
    | none => fd.params

/-- Elaborates a function, method or initializer. An `out` result is the
caller's, like a `mut` parameter. A `deinit` parameter of a method dies
field by field, each field a slot of its own, and the fields of one such
parameter that die at one operation die in the order it reads them (#842).
One assigned whole dies whole first (`wholeDrops`). -/
def elabFun (prog : Program) (fd : FunDecl) (init : Bool := false) : FunDecl :=
  let env := bodyEnv prog fd
  let dying := dyingParams prog fd.params
  let parts := keptParts dying (assignedParts prog env fd.params fd.body)
  let body := namedTemps prog env (markBlock prog env fd.body)
  -- The parameter types in slotsOf and bodyEnv are separate lists.
  -- Share the actual environment before descending into leading loops.
  let base := (refreshed (slotsOf dying parts fd.params, env)).1
  let slots := { callSlots prog base env base body with callees := namedPlaces prog }
  let body := wholeDrops prog slots env dying body
  let out := outResult fd ++ (if init then paramSlots [.out] fd.params else [])
  let kept := slots.kept ++ out ++ paramParts [.out] fd.params parts
  let result := resultSlot fd
  let returned := result ++
    if init then paramSlots [.out] fd.params ++ paramParts [.out] fd.params parts else []
  let standing : Standing :=
    { prog, sl := slots, env, order := (ownedSlots prog fd.params ++ out).map rootOf }
  let elaborated := withEdges standing (fun body =>
    elabBody prog { slots with kept, returned, result, refResult := fd.origin.isSome }
      (env ++ [(resultName, fd.result)]) (ownedSlots prog (writtenParams prog fd) ++ out) body
      (paramParts [.owned, .mutable, .deinit] fd.params parts)) body
  let ordered := if dying.isEmpty then elaborated else
    readBlock { dying := dying.map (·.1), prog, slots, env } [] elaborated
  { fd with body := match fd.resultOut with
      | some p => skipEntry p.name ordered
      | none => if init then skipEntry "self" ordered else ordered }

end MojoGrimoire.Elab
