import MojoGrimoireProofs.Check.CallExprCases
import MojoGrimoireProofs.Check.LocationReads
import MojoGrimoireProofs.Check.KeepSimple
import MojoGrimoireProofs.Check.ArgOrderFacts
import MojoGrimoireProofs.Check.KeepReads
import MojoGrimoireProofs.Check.ListElementWrite
import MojoGrimoireProofs.Check.RefPassing

/-!
Passing overlapping parts of a variable to a call (#34). A field
path can pass through several structs. For two direct borrows of
the same variable, one path being a prefix of the other is enough
to force both to be reads. The same argument applies to lists.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core CallInput TypeCleanup RootCleanup

/-- A place whose variable is no reference goes through no part that a
returned reference points to. -/
theorem throughPart_local {vars : List VarState} {p : Place} {v : VarState}
    (found : vars.find? (·.name == (splitPlace p).1) = some v)
    (plain : ∀ os ss m tmp, v.access ≠ .alias os ss m tmp) : throughPart vars p = false := by
  unfold throughPart
  rw [found]
  split
  · next eq => cases eq; exact absurd rfl (plain _ _ _ _)
  · rfl

/-- A direct place passed by location to a read or mutable
parameter contributes exactly one location with the same shape. -/
theorem locationArgs_direct {prog : Program} {s : State} {prm : Param} {p : Place} {path : Shape}
    (borrow : passedByValue prog prm = false)
    (view : isView prm.ty = false) (own : (prm.name == joinedParam) = false) (plain : holdsPointer prm.ty = false)
    (direct : resolvePlace s.vars p = [p]) (through : throughPart s.vars p = false)
    (int : (intElemBool prog p).run s = .ok (false, s))
    (shape : (placeShape prog p).run s = .ok (some path, s)) :
    (locationArgs prog [prm] [.place p]).run s =
      .ok ([{ conv := prm.conv, place := p, places := [p], shapes := [some path], param := prm.name }], s) := by
  have placed : (passedPlace prog prm.conv p).run s =
      .ok ({ conv := prm.conv, place := p, places := [p], shapes := [some path] }, s) := by
    rw [passedPlace_eq _ _ _ through, direct]
    simp only [List.mapM_cons, List.mapM_nil, bind_assoc, bind_value shape, pure_bind]
    rfl
  rw [locationArgs_cons _ _ _ _ _ view own plain, locationArgs_nil, pure_bind]
  simp only [borrow, Bool.false_eq_true, ite_false,
    bind_value int, Bool.and_false, bind_value placed]
  rfl

/-- Locating the arguments of a call adds each argument's locations
before those of the remaining arguments. -/
theorem locationArgs_prepend (prog : Program) (prm : Param) (ps : List Param) (a : Expr) (args : List Expr)
    (view : isView prm.ty = false) (own : (prm.name == joinedParam) = false) (plain : holdsPointer prm.ty = false) :
    locationArgs prog (prm :: ps) (a :: args) = (do
      let rest ← locationArgs prog ps args
      let first ← locationArgs prog [prm] [a]
      pure (first ++ rest)) := by
  rw [locationArgs_cons _ _ _ _ _ view own plain, locationArgs_cons _ _ _ _ _ view own plain, locationArgs_nil, pure_bind]
  congr 1
  funext rest
  split
  · simp
  split
  · simp
  split
  · simp only [bind_assoc]
    congr 1
    funext b
    split
    · simp
    simp
  split
  · simp only [bind_assoc]
    congr 1
    funext b
    split
    · simp
    simp only [bind_assoc]
    congr 1
    funext r
    split <;> simp
  simp only [bind_assoc]
  congr 1
  funext r
  split <;> simp

/-- A path that is a prefix of another leaves its rest. -/
theorem stepRests_prefix {p q : List ShapeStep} (pre : p.isPrefixOf q = true) : stepRests p q ≠ [] := by
  have go : ∀ (p q : List ShapeStep) (n : Nat), p.length < n → p.isPrefixOf q = true → stepRests.go n p q ≠ [] := by
    intro p
    induction p with
    | nil =>
      intro q n lt _
      cases n with
      | zero => cases lt
      | succ n => simp [stepRests.go]
    | cons a p ih =>
      intro q n lt pre
      cases n with
      | zero => cases lt
      | succ n =>
        cases q with
        | nil => simp at pre
        | cons b q =>
          simp only [List.isPrefixOf, Bool.and_eq_true] at pre
          obtain ⟨same, pre⟩ := pre
          have rest := ih q n (by simpa using lt) pre
          have named (r s : Name) (same : (ShapeStep.part r == ShapeStep.part s) = true) : (r == s) = true := same
          cases a <;> cases b <;> first
            | (have eq := named _ _ same; simpa only [stepRests.go, eq, ite_true] using rest)
            | (simpa only [stepRests.go, same, ite_true] using rest)
            | cases same
  exact go p q _ (by omega) pre

/-- A direct mutable location cannot overlap another argument
along a prefix of the same path, unless both are parts of cases or a closure captured it. -/
theorem checkExclusive_direct {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post)
    (mutable : l.conv = .mutable) (own : l.captured = false)
    {a b : Place} {x : Name} {p q : List ShapeStep}
    (left : (a, some (x, p)) ∈ l.located) (right : (b, some (x, q)) ∈ o.located)
    (whole : caseHolder? a = none ∨ caseHolder? b = none)
    (over : p.isPrefixOf q = true ∨ q.isPrefixOf p = true) : False := by
  have apart := RefFacts.checkExclusive_apart ok split other mutable own _ left _ right
  have shapes : clashes a (some (x, p)) b (some (x, q)) = shapesOverlap (x, p) (x, q) := by
    unfold clashes
    split
    · next here there => rcases whole with none | none <;> simp_all
    · next one two _ => cases one; cases two; rfl
    · next no => exact absurd rfl (no _ _ rfl)
  simp only [shapes, shapesOverlap, BEq.rfl, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false',
    List.isEmpty_iff] at apart
  rcases over with pre | pre
  · exact stepRests_prefix pre apart.1
  · exact stepRests_prefix pre apart.2

/-- Struct lookup for a direct field chain uses the first declaration
of the given name. -/
theorem findStruct_table {prog : Program} {s : Name} {sd : StructDecl}
    (found : prog.structs.find? (·.name == s) = some sd) (own : s.endsWith "}" = false) :
    findStruct prog s = some sd := by
  simp [findStruct, heldStruct_own own, found]

/-- An ordinary function found by name is the selected callee. -/
theorem findCallee_direct {prog : Program} {f : Name} {fd : FunDecl}
    (found : prog.funs.find? (·.name == f) = some fd) : findCallee prog f = some fd := by
  simp [findCallee, findFun, found]

end MojoGrimoire.Check
