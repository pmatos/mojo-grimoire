import MojoGrimoire.Comptime.Grant

/-!
What a claim gives ends with the claim (#1945).

The pass that checks each declaration gives a type all that some claim gives it, at once
(`MojoGrimoire.Comptime.widen`). So each block where claims hold is marked, and the program
is checked again as each part of it sees the types: once without what those claims give, where the
marked blocks stand for code that never ends, and once for each set of claims with only the blocks
where they hold (`tests/sweep/conditional-conformance/README.md`, points 8 and 9).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The statement that marks where the claims of index `i` in `State.regions` hold: from
there to the end of the block. It does nothing, and no program writes a loop with an empty
body. -/
def claimsMark (i : Nat) : Stmt := .ifElse (.bool false) [.whileLoop (.bool false) [], .discard (.int i)] []

/-- The index that the statement gives, if it is such a mark. -/
def claimsMark? : Stmt → Option Nat
  | .ifElse (.bool false) [.whileLoop (.bool false) [], .discard (.int i)] [] => some i.toNat
  | _ => none

/-- The mark of a block of the scope `sc`, if claims hold there. -/
def markClaims (sc : Scope) : M (List Stmt) := do
  if sc.facts.isEmpty then return []
  let regions := (← get).regions
  let i := regions.idxOf sc.facts
  if i == regions.length then modify fun st => { st with regions := regions ++ [sc.facts] }
  pure [claimsMark i]

/-- Notes that the claims `facts` hold in the whole of a declaration. -/
def noteWhole (facts : List Claim) : M Unit := do
  unless facts.isEmpty || (← get).whole.contains facts do modify fun st => { st with whole := facts :: st.whole }

mutual
/-- The statement without the marks of its blocks, where the code after one that `keep`
does not hold for never ends. -/
def viewedStmt (keep : Nat → Bool) : Stmt → Stmt
  | .ifElse c a b => .ifElse c (viewedBlock keep a) (viewedBlock keep b)
  | .whileLoop c body => .whileLoop c (viewedBlock keep body)
  | s => s

/-- The block without marks (`viewedStmt`). -/
def viewedBlock (keep : Nat → Bool) : List Stmt → List Stmt
  | [] => []
  | [s] => match claimsMark? s with
    | some i => if keep i then [.pass] else stubBody
    | none => [viewedStmt keep s]
  | s :: ss => match claimsMark? s with
    | some i => if keep i then viewedBlock keep ss else stubBody
    | none => viewedStmt keep s :: viewedBlock keep ss
end

mutual
/-- Whether the statement has the mark of a block that `p` holds for. -/
def hasMarkStmt (p : Nat → Bool) (s : Stmt) : Bool :=
  (claimsMark? s).any p || match s with
    | .ifElse _ a b => hasMark p a || hasMark p b
    | .whileLoop _ body => hasMark p body
    | _ => false

/-- Whether a statement of the block has such a mark. -/
def hasMark (p : Nat → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => hasMarkStmt p s || hasMark p ss
end

/-- What the claims `facts` give, all of them or those of one list: traits to structs and to
archetypes, and the methods of structs whose `where` they prove. -/
def grantsOf (st : State) (facts : List Claim) : List (Name × Name) :=
  (st.conforms.filter fun (a, _, claim, _) =>
    if isArchetype st.out a then facts.contains claim else proved? facts claim == some true).map (fun (a, k, _) => (a, k)) ++
  (st.waiting.filter fun (_, _, claim) => proved? facts claim == some true).map fun (x, m, _) => (x, "." ++ m)

/-- The struct `sd` of the program `p` with only what `held` gives it (`grantsOf`). A method
whose `where` is not proved has a name that no call finds. -/
def viewedStruct (st : State) (p : Program) (held : List (Name × Name)) (sd : StructDecl) : StructDecl :=
  let traits := (st.widened.reverse.filter fun (a, k) => a == sd.name && held.contains (a, k)).map (·.2)
  let shape (fd : FunDecl) := (fd.name, fd.params.map (·.ty))
  let sd := match st.before.lookup sd.name with
    | none => sd
    | some old =>
      if !old.archetype then withTraits { sd with copying := old.copying, conformances := old.conformances } traits else
      let wide := traits.foldl (withBound p) old
      { wide with methods := wide.methods.filter fun fd => sd.methods.any (shape · == shape fd) }
  let hidden := (st.waiting.filter fun (x, m, _) => x == sd.name && !held.contains (x, "." ++ m) &&
    sd.methods.countP (·.name == m) == 1).map (·.2.1)
  let named (m : Name) : Name := if hidden.contains m then "$unproved " ++ m else m
  if hidden.isEmpty then sd else
    { sd with methods := sd.methods.map fun fd => { fd with name := named fd.name }, statics := sd.statics.map named }

/-- A way to see the program that the pass made: which marked blocks are there, what each
type has, everything if that is `none`, and the marks of which a body must have one to be read. -/
structure ClaimedView where
  keep : Nat → Bool := fun _ => true
  read : Option (Nat → Bool) := none
  held : Option (List (Name × Name)) := none

/-- The program `p` in the view `v`. -/
def ClaimedView.of (v : ClaimedView) (st : State) (p : Program) : Program :=
  let block (b : List Stmt) := if v.read.all (hasMark · b) then viewedBlock v.keep b else stubBody
  let fun_ (fd : FunDecl) : FunDecl := { fd with body := block fd.body }
  let struct (sd : StructDecl) : StructDecl := { sd with
    init := sd.init.map fun_, deinit := sd.deinit.map block
    methods := sd.methods.map fun_, replacedInits := sd.replacedInits.map fun_ }
  { p with
    funs := p.funs.map fun_
    structs := p.structs.map fun sd => struct (v.held.elim sd (viewedStruct st p · sd)) }

/-- The state `st` in the view `v`. -/
def ClaimedView.state (v : ClaimedView) (st : State) : State :=
  { st with
    out := { st.out with structs := v.held.elim st.out.structs fun g => st.out.structs.map (viewedStruct st st.out g) }
    unchosen := st.unchosen.map fun (w, ss) => (w, viewedBlock v.keep ss) }

/-- The views in which the program is checked after the one that has everything. What holds
in the whole of a declaration is there in each. The first of them has nothing else and each body, so
the others have only the bodies with a block that needs what they add. -/
def claimedViews (st : State) : List ClaimedView :=
  let whole := ((st.whole.filter fun facts => proved? facts (.truth false) != some true).flatMap (grantsOf st)).eraseDups
  let more := st.regions.map fun facts => (grantsOf st facts).filter (!whole.contains ·)
  if more.all (·.isEmpty) then [] else
  let view (held : List (Name × Name)) : ClaimedView :=
    { keep := fun i => (more[i]?).all (·.all held.contains), held := some (whole ++ held)
      read := if held.isEmpty then none else some fun i => (more[i]?).any fun gs => !gs.isEmpty && gs.all held.contains }
  view [] :: ((more.filter (!·.isEmpty)).eraseDups).map view

end MojoGrimoire.Comptime
