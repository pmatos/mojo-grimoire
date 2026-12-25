import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Comptime.Expand

/-!
Shrinking a generated program (#500): the smaller programs that one step
reaches, and a greedy search that keeps taking the first of them that is
still a defined program and still has a property, as QuickCheck and
C-Reduce do.

A step removes a statement, a declaration or an argument, replaces a block
statement by one of its blocks, or replaces an expression by one of its
operands or by a literal nearer `0`. Most steps make a program that is not
valid, which reads a variable it no longer declares, or has the wrong type;
`defined` throws each of those away. So a shrunk program is always
accepted, defined, and printable, whatever the property: C-Reduce found
that a reducer left alone turns a miscompilation into a program whose
behaviour is undefined, which "reproduces" for the wrong reason.
-/

namespace MojoGrimoireGen

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Print

/-- The fuel of a run of a generated program. Fuel bounds the iterations
of a loop and the depth of evaluation, not the number of steps: a
generated program of the scalar fragment needs under 100, and a candidate
of shrinking whose loop no longer ends stops here, soon. -/
def genFuel : Nat := 2000

/-- The program `raw`, as the parser reads it, with the types that inference
gives it. Its compile-time code, if it has any, is replaced first by what it
stands for; where that fails, the code stays, and the checker rejects it. -/
def typed (raw : Program) : Program :=
  if !MojoGrimoire.Comptime.usesComptime raw then inferRaw raw else
  match MojoGrimoire.Comptime.expand (fun _ => none) raw with
  | .ok prog => inferRaw prog
  | .error _ => inferRaw raw

/-- The outcome that the model predicts for a program as the parser reads
it, before inference, when the program is a defined one: its printed text
reads back as itself, validation accepts it, and its run finishes, or fails
with an index out of bounds or an error that leaves `main`, within
`genFuel`. A run that gets stuck, runs
out of fuel or is rejected is no defined program. -/
def defined (raw : Program) : Option Outcome :=
  match run (typed raw) genFuel with
  | .finished out => if raw.roundTrips then some (.finished out) else none
  | .failed .indexOutOfBounds out =>
    if raw.roundTrips then some (.failed .indexOutOfBounds out) else none
  | .failed (.raised m) out => if raw.roundTrips then some (.failed (.raised m) out) else none
  | _ => none

mutual
/-- The places one step smaller than `p`: the base of a field or an index,
or `p` with a smaller index. -/
def placeShrinks : Place → List Place
  | .var _ => []
  | .deref x e => (exprShrinks e).map (.deref x ·)
  | .field b f => b :: (placeShrinks b).map (.field · f)
  | .index b i => b :: (placeShrinks b).map (.index · i) ++ (exprShrinks i).map (.index b ·)
  | .transferred b => b :: (placeShrinks b).map .transferred

/-- The expressions one step smaller than `e`: its operands, a literal
nearer `0`, or `e` with one operand smaller. -/
def exprShrinks : Expr → List Expr
  | .int k =>
    if k == 0 then [] else [.int 0] ++ (if k.natAbs > 1 then [.int (k / 2)] else [])
  | .num _ => [.int 0]
  | .bool b => if b then [.bool false] else []
  | .str s => if s.isEmpty then [] else [.str ""]
  | .place p => [.int 0, .bool false] ++ (placeShrinks p).map .place
  | .transfer p => .place p :: (placeShrinks p).map .transfer
  | .copy p => .place p :: (placeShrinks p).map .copy
  | .call f args => args ++ (argsShrinks args).map (.call f ·)
  | .method p m args => .place p :: args ++ (argsShrinks args).map (.method p m ·) ++
    (placeShrinks p).map (.method · m args)
  | .unary op a => a :: (exprShrinks a).map (.unary op ·)
  | .binary op a b => [a, b] ++ (exprShrinks a).map (.binary op · b) ++
    (exprShrinks b).map (.binary op a ·)
  | .list t es => es ++ (argsShrinks es).map (.list t ·)
  | .listInit t es => es ++ (argsShrinks es).map (.listInit t ·)
  | .funRef _ => []
  | .callValue t c args => args ++ (argsShrinks args).map (.callValue t c ·)
  | .withDrops .. | .temp .. => []

/-- The lists one step smaller than `es`: one element removed or smaller. -/
def argsShrinks : List Expr → List (List Expr)
  | [] => []
  | e :: es => es :: (exprShrinks e).map (· :: es) ++ (argsShrinks es).map (e :: ·)
end

mutual
/-- What may stand for the statement `s` one step smaller: the statements
of one of its blocks, or `s` with a smaller part. -/
def stmtShrinks : Stmt → List (List Stmt)
  | .decl x t (some e) => [.decl x t none] :: (exprShrinks e).map fun e' => [.decl x t (some e')]
  | .refDecl x e => (exprShrinks e).map fun e' => [.refDecl x e']
  | .assign p e => (exprShrinks e).map (fun e' => [.assign p e']) ++
    (placeShrinks p).map fun p' => [.assign p' e]
  | .expr e => (exprShrinks e).map fun e' => [.expr e']
  | .discard e => (exprShrinks e).map fun e' => [.discard e']
  | .print args => (argsShrinks args).map fun as => [.print as]
  | .ifElse c a b => [a, b] ++ (exprShrinks c).map (fun c' => [.ifElse c' a b]) ++
    (blockShrinks a).map (fun a' => [.ifElse c a' b]) ++
    (blockShrinks b).map fun b' => [.ifElse c a b']
  | .whileLoop c body => (exprShrinks c).map (fun c' => [.whileLoop c' body]) ++
    (blockShrinks body).map fun body' => [.whileLoop c body']
  | .ret (some e) => (exprShrinks e).map fun e' => [.ret (some e')]
  | .pass | .loopExit _ | .decl _ _ none | .ret none | .drop _ | .dropIfPresent _ => []

/-- The blocks one step smaller than `ss`: a statement removed, or a whole
pattern that takes a tuple apart, or a statement replaced by what may stand
for it. -/
def blockShrinks : List Stmt → List (List Stmt)
  | [] => []
  | s :: rest =>
    let pattern := match s with
      | .decl x _ _ => if isUnpacked x then [(patternSplit rest).2] else []
      | _ => []
    pattern ++ rest :: (stmtShrinks s).map (· ++ rest) ++ (blockShrinks rest).map (s :: ·)
end

/-- The functions one step smaller than `fd`: its body smaller. -/
def funShrinks (fd : FunDecl) : List FunDecl :=
  (blockShrinks fd.body).map fun b => { fd with body := b }

/-- The list `xs` with its `i`-th element replaced by each of `f` of it. -/
def replaceEach {α : Type} (xs : List α) (f : α → List α) : List (List α) :=
  (List.range xs.length).flatMap fun i =>
    match xs[i]? with
    | some x => (f x).map fun y => xs.set i y
    | none => []

/-- `sd` with the methods `ms`, and as required or static only those of them
that were. -/
def withMethods (sd : StructDecl) (ms : List FunDecl) : StructDecl :=
  let kept (f : Name) := ms.any (·.name == f)
  { sd with methods := ms, required := sd.required.filter kept, statics := sd.statics.filter kept }

/-- The structs one step smaller than `sd`: a method, a conformance or the
destructor removed, a method smaller, or its initializer's or destructor's
body smaller. -/
def structShrinks (sd : StructDecl) : List StructDecl :=
  (List.range sd.methods.length).map (fun i => withMethods sd (sd.methods.eraseIdx i)) ++
  (List.range sd.conformances.length).map (fun i =>
    { sd with conformances := sd.conformances.eraseIdx i }) ++
  (if sd.deinit.isSome then [{ sd with deinit := none }] else []) ++
  (replaceEach sd.methods funShrinks).map (fun ms => { sd with methods := ms }) ++
  (sd.init.map fun fd => (funShrinks fd).map fun fd' => { sd with init := some fd' }).getD [] ++
  (sd.deinit.map fun b => (blockShrinks b).map fun b' => { sd with deinit := some b' }).getD []

/-- The programs one step smaller than `prog`: a function or a struct
removed, or one of them smaller. Removing a declaration, or a method,
renumbers what follows it, so a candidate takes the default order of its
declarations, the order that the printer writes and the parser reads
when nothing else was recorded. -/
def programShrinks (prog : Program) : List Program :=
  let reorder (p : Program) : Program := { p with order := { p with order := [] }.declOrder }
  let withFuns (fs : List FunDecl) : Program :=
    let kept (f : Name) := fs.any (·.name == f)
    { prog with funs := fs, generics := prog.generics.filter (kept ·.1), markers := prog.markers.filter (kept ·.1) }
  let funs := (List.range prog.funs.length).map (fun i => withFuns (prog.funs.eraseIdx i)) ++
    (replaceEach prog.funs funShrinks).map fun fs => { prog with funs := fs }
  let structs := (List.range prog.structs.length).map (fun i =>
      { prog with structs := prog.structs.eraseIdx i }) ++
    (replaceEach prog.structs structShrinks).map fun ss => { prog with structs := ss }
  -- Body-only steps keep the order; the others renumber.
  let sameShape (p : Program) := p.funs.length == prog.funs.length &&
    p.structs.length == prog.structs.length &&
    (p.structs.zip prog.structs).all fun (a, b) =>
      a.methods.length == b.methods.length && a.deinit.isSome == b.deinit.isSome
  (funs ++ structs).map fun p => if sameShape p then p else reorder p

/-- The defined programs one step smaller than `prog`, with their
outcomes. -/
def definedShrinks (prog : Program) : List (Program × Outcome) :=
  (programShrinks prog).filterMap fun p => (defined p).map (p, ·)

/-- The first defined program one step smaller than `prog` whose outcome
has the property `keep`. -/
def shrinkStep (keep : Program → Outcome → Bool) (prog : Program) : Option Program :=
  (programShrinks prog).findSome? fun p =>
    (defined p).bind fun o => if keep p o then some p else none

/-- Shrinks `prog`, which has the property `keep`, for at most `steps`
steps: each step takes the first defined program one step smaller whose
outcome still has it. -/
def shrink (keep : Program → Outcome → Bool) (prog : Program) : Nat → Program
  | 0 => prog
  | steps + 1 =>
    match shrinkStep keep prog with
    | some p => shrink keep p steps
    | none => prog

end MojoGrimoireGen
