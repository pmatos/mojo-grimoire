import MojoGrimoire.Elab.Origins

/-!
The assigned parts of a function body.

A proper part of a variable, a field or a field of one, is a slot of its
own when the body assigns it while it may already hold a value: the
assignment replaces that value, which then dies at its last use, which may
lie before the assignment (#396). A scan of the body finds those parts. It
follows, for each variable, the paths that may hold a value and those whose
value was moved away, so that a struct built field by field, whose fields
hold nothing before their first assignment, keeps them until the variable
dies. The parts of a loop are those that its second iteration assigns,
from the paths that the first one leaves; those paths are followed
without scanning the body for parts, so nested loops are scanned once
each (#834). A place on a line of its own, and `p^` there, move nothing
but what their indices transfer (#719).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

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
  /-- All paths through this statement or block return. -/
  returns : Bool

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

/-- An earlier move rules out a replacement only if neither arm can
still hold the path. In particular, one arm can refill a moved field
while the other leaves it empty. The drops on branch edges already
test for a value before destroying it (#775). -/
def emptyAfterIf (yesHeld yesEmpty noHeld noEmpty : List (Name × Path)) : List (Name × Path) :=
  (union yesEmpty noEmpty).filter fun (x, path) =>
    !holdsAbove yesHeld yesEmpty x path && !holdsAbove noHeld noEmpty x path

mutual
/-- The paths whose value the place `p` moves away: each `q^` in it. -/
def emptyPlace (empty : List (Name × Path)) : Place → List (Name × Path)
  | .var _ => empty
  | .field p _ => emptyPlace empty p
  | .index p i => emptyExpr (emptyPlace empty p) i
  | .transferred p => emptyPlace empty p
  | .deref _ e => emptyExpr empty e

/-- The paths whose value the expression `e` moves away: each `q^` in it,
its indices included. -/
def emptyExpr (empty : List (Name × Path)) : Expr → List (Name × Path)
  | .int _ | .num _ | .bool _ | .str _ => empty
  | .place p | .copy p => emptyPlace empty p
  | .transfer p =>
    let (x, path) := splitPlace p
    if splitPlace.indexed p then emptyPlace empty p else
      emptyPlace (markEmpty empty x path) p
  | .call _ es | .list _ es | .listInit _ es => emptyExprs empty es
  | .method p _ es => emptyExprs (emptyPlace empty p) es
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => emptyExpr empty a
  | .binary _ a b => emptyExpr (emptyExpr empty a) b
  | .funRef _ => empty
  | .callValue _ c es => emptyExprs (emptyExpr empty c) es

/-- The paths whose value the expressions `es` move away. -/
def emptyExprs (empty : List (Name × Path)) : List Expr → List (Name × Path)
  | [] => empty
  | e :: es => emptyExprs (emptyExpr empty e) es
end

mutual
/-- The paths that may hold a value after the statement `s`, and those
whose value was moved away: what the scan of `s` leaves (`scanStmt_state`),
found without its parts. A loop may not run, so it leaves both as they
were. -/
def stateStmt (held empty : List (Name × Path)) : Stmt → List (Name × Path) × List (Name × Path) × Bool
  | .decl x _t init =>
    (if init.isSome then markHeld held x [] else held,
      match init with | some e => fillEmpty (emptyExpr empty e) x [] | none => empty, false)
  | .refDecl _ e => (held, emptyExpr empty e, false)
  | .assign p e =>
    let (x, path) := splitPlace p
    (markHeld held x path, fillEmpty (emptyExpr empty e) x path, false)
  | .expr (.place p) | .expr (.transfer p) => (held, emptyPlace empty p, false)
  | .expr e | .discard e => (held, emptyExpr empty e, false)
  | .print es => (held, emptyExprs empty es, false)
  -- A returning branch contributes no value to a later replacement.
  | .ret _ => ([], [], true)
  | .ifElse c a b =>
    let yes := stateBlock held (emptyExpr empty c) a
    let no := stateBlock held (emptyExpr empty c) b
    (union yes.1 no.1, emptyAfterIf yes.1 yes.2.1 no.1 no.2.1, yes.2.2 && no.2.2)
  | _ => (held, empty, false)

/-- The paths that may hold a value after the block `b`, and those whose
value was moved away. -/
def stateBlock (held empty : List (Name × Path)) : List Stmt → List (Name × Path) × List (Name × Path) × Bool
  | [] => (held, empty, false)
  | s :: rest =>
    let here := stateStmt held empty s
    if here.2.2 then here else stateBlock here.1 here.2.1 rest
end

mutual
/-- The parts that the statement `s` assigns, and the paths that may hold a
value after it. -/
def scanStmt (prog : Program) (env : TyEnv) (refs : List Name) (held empty : List (Name × Path))
    (s : Stmt) : Scan :=
  match s with
  | .decl x _t init =>
    ⟨[], if init.isSome then markHeld held x [] else held,
      match init with | some e => fillEmpty (emptyExpr empty e) x [] | none => empty, false⟩
  | .refDecl _ e => ⟨[], held, emptyExpr empty e, false⟩
  | .assign p e =>
    let (x, path) := splitPlace p
    let empty := emptyExpr empty e
    let here := if path.isEmpty then [] else
      match placeTyOf prog env p, placeTyOf prog env (.var x) with
      | some t, some rt =>
        if splitPlace.indexed p || throughTransfer p || refs.contains x then []
        else if holdsAbove held empty x path && needsDrop t then [(x, rt, path)] else []
      | _, _ => []
    ⟨here, markHeld held x path, fillEmpty empty x path, false⟩
  | .expr (.place p) | .expr (.transfer p) => ⟨[], held, emptyPlace empty p, false⟩
  | .expr e | .discard e => ⟨[], held, emptyExpr empty e, false⟩
  | .print es => ⟨[], held, emptyExprs empty es, false⟩
  | .ret _ => ⟨[], [], [], true⟩
  | .ifElse c a b =>
    let yes := scanBlock prog env refs held (emptyExpr empty c) a
    let no := scanBlock prog env refs held (emptyExpr empty c) b
    ⟨yes.parts ++ no.parts, union yes.held no.held,
      emptyAfterIf yes.held yes.empty no.held no.empty, yes.returns && no.returns⟩
  | .whileLoop c body =>
    -- A second iteration replaces what the first one left at the same path.
    -- Only the paths of the first are needed, and finding them scans no
    -- loop nested in it, so nested loops cost time linear in their depth.
    let first := stateBlock held (emptyExpr empty c) body
    ⟨(scanBlock prog env refs first.1 (emptyExpr first.2.1 c) body).parts, held, empty, false⟩
  | _ => ⟨[], held, empty, false⟩

/-- The parts that the block `b` assigns, and the paths that may hold a
value after it. -/
def scanBlock (prog : Program) (env : TyEnv) (refs : List Name) (held empty : List (Name × Path)) :
    List Stmt → Scan
  | [] => ⟨[], held, empty, false⟩
  | s :: rest =>
    let here := scanStmt prog env refs held empty s
    if here.returns then here else
    let env := match s with
      | .decl x t _ => (x, t) :: env
      | _ => env
    let refs := match s with
      | .refDecl x _ => x :: refs
      | _ => refs
    let tail := scanBlock prog env refs here.held here.empty rest
    ⟨here.parts ++ tail.parts, tail.held, tail.empty, tail.returns⟩
end

mutual
/-- The scan of a statement leaves the paths that `stateStmt` finds. -/
theorem scanStmt_state (prog : Program) (env : TyEnv) (refs : List Name)
    (held empty : List (Name × Path)) (s : Stmt) :
    ((scanStmt prog env refs held empty s).held, (scanStmt prog env refs held empty s).empty,
      (scanStmt prog env refs held empty s).returns) =
      stateStmt held empty s := by
  match s with
  | .ifElse c a b =>
    simp only [scanStmt, stateStmt, ← scanBlock_state prog env refs held (emptyExpr empty c) a,
      ← scanBlock_state prog env refs held (emptyExpr empty c) b]
  | .assign p e => simp only [scanStmt, stateStmt]
  | .expr e => cases e <;> rfl
  | .pass | .decl .. | .refDecl .. | .discard _ | .print _ | .whileLoop .. | .ret _ | .loopExit _
  | .drop _ | .dropIfPresent _ => rfl

/-- The scan of a block leaves the paths that `stateBlock` finds. -/
theorem scanBlock_state (prog : Program) (env : TyEnv) (refs : List Name)
    (held empty : List (Name × Path)) (b : List Stmt) :
    ((scanBlock prog env refs held empty b).held, (scanBlock prog env refs held empty b).empty,
      (scanBlock prog env refs held empty b).returns) =
      stateBlock held empty b := by
  match b with
  | [] => rfl
  | s :: rest =>
    simp only [scanBlock, stateBlock, ← scanStmt_state prog env refs held empty s]
    split
    · rfl
    · exact scanBlock_state prog _ _ _ _ rest
end

/-- The parts that a loop assigns are those that a second pass over its
body assigns after a first one: the second iteration replaces what the
first one left. -/
theorem scanStmt_whileLoop (prog : Program) (env : TyEnv) (refs : List Name)
    (held empty : List (Name × Path)) (c : Expr) (body : List Stmt) :
    (scanStmt prog env refs held empty (.whileLoop c body)).parts =
      let first := scanBlock prog env refs held (emptyExpr empty c) body
      (scanBlock prog env refs first.held (emptyExpr first.empty c) body).parts := by
  simp only [scanStmt, ← scanBlock_state prog env refs held (emptyExpr empty c) body]

/-- A `var`, `mut` or `deinit` parameter starts holding its value whole. -/
def startHeld (params : List Param) : List (Name × Path) :=
  (params.filter fun p => p.conv == .owned || p.conv == .mutable || p.conv == .deinit).map fun p => (p.name, [])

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

end MojoGrimoire.Elab
