import MojoGrimoire.Check.Ownership
import MojoGrimoire.Elab.InPlace
import MojoGrimoire.Elab.Operations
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
the last made first, then locals the last declared first (#199, #407).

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

/-- The places that the operation at the top of the elaborated `e`
destroys once it is done. -/
def topDrops : Expr → List Place
  | .withDrops _ _ early post => early ++ post
  | _ => []

/-- The slots of `d` that die before the store, in the order of `owned`,
when the top operation of `e` reads the old value of `p` where it is
(#252); `none` otherwise. An old whole slot or field dies in its place,
and an element's or a reference's old value dies at the store, after the
rest. -/
def storeSplit (ctx : Ctx) (p : Place) (e e' : Expr) (d : List Place) : Option (List Place) :=
  let before (x : Place) :=
    if ctx.owned.contains x then d.filter (ctx.owned.takeWhile (· != x)).contains else []
  if ctx.sl.isSlot p then
    if !(topPlaces ctx e).any (overlaps p) then none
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

/-- The elaboration of the assignment `p = e`, given the slots live after
it. The indices of `p` are evaluated first, and a slot whose last use is
one of them dies there (#306). The old value dies with the values `e` last
uses, before or at the store, unless it dies at the top of `e` too
(`storeSplit`); a whole slot's new value that is not live after the
statement dies last (#252). -/
def elabAssign (ctx : Ctx) (p : Place) (e : Expr) (after : List Place) : List Stmt :=
  let sl := ctx.sl
  let target := if sl.isSlot p then sl.above p else sl.of p
  let live := union (diff after (if sl.isSlot p then sl.defines p else [])) target
  let late := match p with | .index q _ => placeTyOf ctx.prog ctx.env q == some .int | _ => false
  let (q, pending) := elabPlace { ctx with indexOwned := true } p (union after (uses sl e)) late
  let e' := elabExpr ctx true e live
  let gone := e'.dropped ++ consumedIn ctx e ++ consumedIndex ctx p ++ placeDrops q
  let out := buildInPlace ctx p e e'.out
  let dead := union (diff (dying sl (.assign p e) gone after)
    (retained sl ctx.mustWrite after (.assign p e))) pending
  let d := ctx.owned.filter (diff e'.uses (union (moves sl e) (union gone live))).contains
  let guarded := (union pending (partlyMoved ctx (.assign p e))).contains
  match (storeSplit ctx p e e'.out d).map (diff · (locSlots ctx.prog sl ctx.env e)) with
  | none => .assign q out :: drops ctx.owned dead guarded
  | some pre =>
    .assign q (beforeStore out pre) ::
      (drops ctx.owned (diff dead (p :: pre)) guarded ++
        drops ctx.owned (dead.filter fun q => q == p && !(dead.any fun g => g != q && belowPlace g q)))

mutual
/-- Elaborates the statement `s`, given the slots live after it. What dies
at it, given what its expressions destroy or consume, dies right after
it. The value an assignment replaces is not live after its expression; a
discarded value dies after what its operation last uses (#191, #250). -/
def elabStmt (ctx : Ctx) (s : Stmt) (after : List Place) : List Stmt :=
  let sl := ctx.sl
  let rest (s' : Stmt) (inner : List Place) : List Stmt :=
    s' :: drops ctx.owned (diff (dying sl s inner after) (retained sl ctx.mustWrite after s))
      (partlyMoved ctx s).contains
  match s with
  | .ifElse c a b =>
    let yes := elabBlockLive ctx a after
    let no := elabBlockLive ctx b after
    let branches := union yes.1 no.1
    let c' := elabExpr ctx true c branches
    let avail := diff (diff (union c'.uses branches) (moves sl c)) (c'.dropped ++ consumedIn ctx c)
    [.ifElse c'.out
      (drops ctx.owned (diff avail yes.1) (fun _ => true) ++ yes.2)
      (drops ctx.owned (diff avail no.1) (fun _ => true) ++ no.2)]
  | .whileLoop c body =>
    let head := diff (liveStmt ctx.prog sl ctx.env (.whileLoop c body) after) (tempsIn c)
    let loop := elabBlockLive ctx body head
    -- Read a returned Boolean reference before either loop edge releases its origins.
    let origins := locSlots ctx.prog sl ctx.env c
    let c' := elabExpr ctx false c (union origins (union loop.1 after))
    let avail := diff (diff (union head origins) (moves sl c)) (c'.dropped ++ consumedIn ctx c)
    .whileLoop c'.out (drops ctx.owned (diff avail loop.1) (fun _ => true) ++ loop.2) ::
      drops ctx.owned (diff avail after) (fun _ => true)
  | .ret value => [.ret (value.map (elabReturn ctx))]
  | .pass => [.pass]
  | .drop p => [.drop p]
  | .dropIfPresent p => [.dropIfPresent p]
  | .decl x t init =>
    let init' := init.map (elabExpr ctx true · after)
    rest (.decl x t (init'.map (·.out)))
      ((init'.map (·.dropped)).getD [] ++ (init.map (consumedIn ctx)).getD [])
  | .refDecl x e =>
    let e' := elabExpr ctx true e after
    rest (.refDecl x e'.out) (e'.dropped ++ consumedIn ctx e)
  | .assign p e => elabAssign ctx p e after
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
    let out := if bareDecl s then [s] else elabStmt { ctx with mustWrite := must } s tail.1
    (liveStmt ctx.prog ctx.sl ctx.env s tail.1, out ++ tail.2)
end

/-- Elaborates the block `b` given the slots live after it. -/
def elabBlock (ctx : Ctx) (b : List Stmt) (after : List Place) : List Stmt :=
  (elabBlockLive ctx b after).2

/-- The paths inside the field `f`, without its first step. -/
def underField (f : Name) (paths : List Path) : List Path :=
  (paths.filter fun p => p.head? == some f && 1 < p.length).map (·.tail)

/-- The paths of the parts of a `t` in field order: a field before those
inside it and before the field declared after it. -/
def orderPaths : Nat → Program → Ty → List Path → List Path
  | 0, _, _, _ => []
  | n + 1, prog, .struct s, paths =>
    match findStruct prog s with
    | none => []
    | some sd =>
      sd.fields.foldr (fun (f, ft) acc =>
        let here := if paths.contains [f] then [[f]] else []
        let subs := underField f paths
        let deeper := match subs with
          | [] => []
          | _ => (orderPaths n prog ft subs).map (f :: ·)
        here ++ deeper ++ acc) []
  | _ + 1, _, _, _ => []

/-- The proper parts that a block assigns, with the type of their variable,
and the paths that may hold a value once it is done. Only an assignment to
a path that may already hold a value makes the part a slot; a part of a
`ref` binding and an element index are no slots. -/
structure Scan where
  parts : List (Name × Ty × Path)
  /-- The paths that may hold a value. -/
  held : List (Name × Path)
  /-- The paths whose value was moved away. -/
  empty : List (Name × Path)

/-- The paths that may hold a value, with `x` holding `path`. -/
def markHeld (held : List (Name × Path)) (x : Name) (path : Path) : List (Name × Path) :=
  if held.any (fun h => h.1 == x && h.2 == path) then held else (x, path) :: held

/-- The paths whose value was moved away, with `x` empty at `path`. -/
def markEmpty (empty : List (Name × Path)) (x : Name) (path : Path) : List (Name × Path) :=
  if empty.any (fun h => h.1 == x && h.2 == path) then empty else (x, path) :: empty

/-- The paths that may still hold a value once the value at `path` of `x`
is assigned: those at or below it that were moved away are filled. -/
def fillEmpty (empty : List (Name × Path)) (x : Name) (path : Path) : List (Name × Path) :=
  empty.filter fun h => !(h.1 == x && path.isPrefixOf h.2)

/-- Whether `x` may still hold a value at `path` or above it. -/
def holdsAbove (held empty : List (Name × Path)) (x : Name) (path : Path) : Bool :=
  held.any (fun h => h.1 == x && h.2.isPrefixOf path) &&
    !empty.any (fun h => h.1 == x && h.2.isPrefixOf path)

mutual
/-- The paths whose value the place `p` moves away: each `q^` in it. -/
def emptyPlace (empty : List (Name × Path)) : Place → List (Name × Path)
  | .var _ => empty
  | .field p _ => emptyPlace empty p
  | .index p i => emptyExpr (emptyPlace empty p) i
  | .transferred p => emptyPlace empty p

/-- The paths whose value the expression `e` moves away: each `q^` in it,
its indices included. -/
def emptyExpr (empty : List (Name × Path)) : Expr → List (Name × Path)
  | .int _ | .bool _ | .str _ => empty
  | .place p | .copy p => emptyPlace empty p
  | .transfer p =>
    let (x, path) := splitPlace p
    if splitPlace.indexed p then emptyPlace empty p else
      emptyPlace (markEmpty empty x path) p
  | .call _ es | .list _ es | .listInit _ es => emptyExprs empty es
  | .method p _ es => emptyExprs (emptyPlace empty p) es
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => emptyExpr empty a
  | .binary _ a b => emptyExpr (emptyExpr empty a) b

/-- The paths whose value the expressions `es` move away. -/
def emptyExprs (empty : List (Name × Path)) : List Expr → List (Name × Path)
  | [] => empty
  | e :: es => emptyExprs (emptyExpr empty e) es
end

mutual
/-- The parts that the statement `s` assigns, and the paths that may hold a
value after it. -/
def scanStmt (prog : Program) (env : TyEnv) (refs : List Name) (held empty : List (Name × Path))
    (s : Stmt) : Scan :=
  match s with
  | .decl x _t init =>
    ⟨[], if init.isSome then markHeld held x [] else held,
      match init with | some e => fillEmpty (emptyExpr empty e) x [] | none => empty⟩
  | .refDecl _ e => ⟨[], held, emptyExpr empty e⟩
  | .assign p e =>
    let (x, path) := splitPlace p
    let empty := emptyExpr empty e
    let here := if path.isEmpty then [] else
      match placeTyOf prog env p, placeTyOf prog env (.var x) with
      | some t, some rt =>
        if splitPlace.indexed p || throughTransfer p || refs.contains x then []
        else if holdsAbove held empty x path && needsDrop t then [(x, rt, path)] else []
      | _, _ => []
    ⟨here, markHeld held x path, fillEmpty empty x path⟩
  | .expr e | .discard e => ⟨[], held, emptyExpr empty e⟩
  | .print es => ⟨[], held, emptyExprs empty es⟩
  | .ret e => ⟨[], held, match e with | some e => emptyExpr empty e | none => empty⟩
  | .ifElse c a b =>
    ⟨(scanBlock prog env refs held (emptyExpr empty c) a).parts ++
      (scanBlock prog env refs held (emptyExpr empty c) b).parts, held, empty⟩
  | .whileLoop c body =>
    let first := scanBlock prog env refs held (emptyExpr empty c) body
    -- A second iteration replaces what the first one left at the same path.
    ⟨(scanBlock prog env refs first.held (emptyExpr first.empty c) body).parts, held, empty⟩
  | _ => ⟨[], held, empty⟩

/-- The parts that the block `b` assigns, and the paths that may hold a
value after it. -/
def scanBlock (prog : Program) (env : TyEnv) (refs : List Name) (held empty : List (Name × Path)) :
    List Stmt → Scan
  | [] => ⟨[], held, empty⟩
  | s :: rest =>
    let here := scanStmt prog env refs held empty s
    let env := match s with
      | .decl x t _ => (x, t) :: env
      | _ => env
    let refs := match s with
      | .refDecl x _ => x :: refs
      | _ => refs
    let tail := scanBlock prog env refs here.held here.empty rest
    ⟨here.parts ++ tail.parts, tail.held, tail.empty⟩
end

/-- A `var` or `mut` parameter starts holding its value whole. -/
def startHeld (params : List Param) : List (Name × Path) :=
  (params.filter fun p => p.conv == .owned || p.conv == .mutable).map fun p => (p.name, [])

/-- The assigned parts of a block, in field order and with no duplicates. -/
def orderedParts (prog : Program) (raw : List (Name × Ty × Path)) : List Place :=
  (raw.map (·.1)).eraseDups.flatMap fun x =>
    match raw.find? (fun r => r.1 == x) with
    | none => []
    | some (_, t, _) =>
      let paths := ((raw.filter fun r => r.1 == x).map fun r => r.2.2).eraseDups
      (orderPaths ((paths.map List.length).sum + 1) prog t paths).map (partPlace x)

/-- The parts of a body whose replaced value it destroys early. -/
def assignedParts (prog : Program) (env : TyEnv) (params : List Param) (body : List Stmt) :
    List Place :=
  orderedParts prog (scanBlock prog env [] (startHeld params) [] body).parts

/-- Elaborates a function body. `params` are the slots the function owns on
entry, in the order they die; those the body never uses before it defines
them are dropped before it runs. Each owned slot is followed by its
assigned parts, and a part of a parameter the function does not own, such
as `self` in an initializer, is owned for its own destruction alone and
dies first. The slots the caller reads (`Slots.kept`) are live once it
ends; the locals die after them, the last declared first. -/
def elabBody (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) : List Stmt :=
  let declared := union params (declaredBlock body).reverse
  let owned := declared.flatMap fun p => p :: sl.partsUnder (splitPlace p).1
  let orphans := sl.parts.filter fun q =>
    !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
  let owned := orphans ++ owned
  let block := elabBlockLive ⟨prog, sl, owned, env, params, false, []⟩ body sl.kept
  drops owned (diff params block.1) ++ block.2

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
caller's, like a `mut` parameter. -/
def elabFun (prog : Program) (fd : FunDecl) : FunDecl :=
  let env := paramEnv fd.params
  let parts := assignedParts prog env fd.params fd.body
  let body := (tempBlock prog env 0 fd.body).1
  let slots := slotsOf none parts fd.params
  let out := outResult fd
  let kept := slots.kept ++ out ++ paramParts [.out] fd.params parts
  let elaborated := elabBody prog { slots with kept } env
    ((ownedParams fd.params).reverse ++ out) body
  { fd with body := match fd.resultOut with
      | some p => skipEntry p.name elaborated
      | none => elaborated }

/-- Elaborates the body of the `__deinit__` of the struct `sd`: each field
is a slot of its own, and those whose values are dropped are owned. -/
def elabDeinit (prog : Program) (sd : StructDecl) (body : List Stmt) : List Stmt :=
  let self : Param := ⟨.deinit, "self", .struct sd.name⟩
  let body := (tempBlock prog (paramEnv [self]) 0 body).1
  elabBody prog (slotsOf (some (sd.fields.map (·.1))) [] [self]) (paramEnv [self])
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
