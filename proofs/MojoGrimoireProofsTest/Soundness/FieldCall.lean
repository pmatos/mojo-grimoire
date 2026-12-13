import MojoGrimoireProofs.Soundness.FieldCall
import MojoGrimoireProofs.Soundness.StructEffect

/-! Returning from a checked call after writing through nested borrows. -/
namespace MojoGrimoireTest.Soundness.FieldCall

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def borrowed : Env := [("q", ⟨⟨0, [.field "left"]⟩, false, .struct "Pair", false⟩)]
private def field (x : Name) : Expr := .place (.field (.var "q") x)
private def params : List Param := [⟨.mutable, "a", .int⟩, ⟨.read, "copy", .int⟩, ⟨.mutable, "b", .int⟩]
private def args := [field "a", field "a", field "b"]

example : fieldWrites borrowed args params =
    [⟨0, [.field "left", .field "a"]⟩, ⟨0, [.field "left", .field "b"]⟩] := by rfl

private def offset : FunDecl :=
  {name := "offset", params := params, result := .int, body :=
    [.assign (.var "a") (.int 7), .assign (.var "b") (.place (.var "copy")), .ret (some (.place (.var "a")))]}

private def pairParams : List Param := [⟨.mutable, "q", .struct "Pair"⟩, ⟨.read, "r", .struct "Pair"⟩]
private def relay : FunDecl :=
  {name := "relay", params := pairParams, result := .int, body :=
    [.assign (.field (.var "q") "a") (.place (.field (.var "r") "b")), .ret (some (.call "offset" args))]}
private def stamp : FunDecl :=
  {name := "stamp", params := pairParams, result := .noneType, body :=
    [.assign (.field (.var "q") "a") (.int 7)]}

private def pairs : Program :=
  ⟨[⟨"Pair", [("a", .int), ("b", .int)], .none, true, none, none, [], [], false, []⟩,
    ⟨"Outer", [("left", .struct "Pair"), ("right", .struct "Pair")], .none, true, none, none, [], [], false, []⟩],
    [offset, relay, stamp, {name := "main", params := [], result := .noneType, body := []}], []⟩

private def caller : FunDecl :=
  {name := "f", params := [⟨.mutable, "p", .struct "Outer"⟩], result := .noneType, body := []}
private def start := funStart pairs caller .flow
private def outer : Env := [("p", ⟨⟨0, []⟩, false, .struct "Outer", false⟩)]
private def pairArgs : List Expr := [.place (.field (.var "p") "left"), .place (.field (.var "p") "right")]
private def left : Ref := ⟨0, [.field "left"]⟩
private def first : Ref := ⟨0, [.field "left", .field "a"]⟩
private def right : Ref := ⟨0, [.field "right"]⟩

#guard checkProgram pairs matches .ok ()
#guard structFree pairs "stamp"
#guard (checkExprAs pairs false (.call "stamp" pairArgs)).run start matches .ok (.noneType, _)
#guard (checkExprAs pairs false (.call "relay" pairArgs)).run start matches .ok (.int, _)
example : fieldWrites outer pairArgs pairParams = [left] := by rfl

/-- Prove the block premise for a real assignment at every smaller fuel.
The write to q.a is within the permission for q, even below a borrow. -/
private theorem stamps (ok : checkProgram pairs = .ok ()) (fuel : Nat) : FieldBlock pairs stamp fuel := by
  intro n _ m env cells frame
  refine ⟨true, (funStart pairs stamp .flow).vars, fun _ => rfl, ?_⟩
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    obtain ⟨head, tail, rfl⟩ := List.exists_cons_of_ne_nil (show env ≠ [] from by
      intro eq
      have len := cells.length
      simp [eq, stamp, pairParams] at len)
    have firstCell := cells.cells ⟨.mutable, "q", .struct "Pair"⟩ head (.head _)
    obtain ⟨name, base, v, eq, held, value, path⟩ := firstCell
    have whole : WholeValue pairs (.struct "Pair") v := value.whole (by simp)
    have root : StructRoot m.store base := path.elim (fun h => .ofRoot h held whole) (·.2.2)
    have find : (head :: tail).lookup "q" = some ⟨base, false, .struct "Pair", false⟩ := by
      obtain ⟨x, b⟩ := head
      change x = "q" at name
      subst x
      exact congrArg some eq
    have fieldA : FieldPath pairs (.struct "Pair") (["a"].map Step.field) .int := .field rfl rfl .nil
    have step := assignStructField (m := m) (fuel := n) (p := .field (.var "q") "a") (e := .int 7)
      (Q := fun _ mid => mid = m.store) ok frame.noDeinit find rfl fieldA (fun k _ => by
        have read : ReadOnly (evalExpr pairs k (head :: tail) (.int 7)) m (.intLit 7) := fun _ => readInt ..
        exact read.executes.weaken (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, .scalar (.intLit _), root, _, held, whole⟩))
      false
    apply step.noReturn.bind
    rintro _ state ⟨rfl, w, mid, rfl, write⟩
    have effect : OverwritesAt [⟨base.loc, base.path ++ [.field "a"]⟩] (head :: tail) m.store state.store :=
      write.overwrites root held whole ⟨head, .head _, by rw [eq]⟩ (.head _)
    have allowed : OverwritesAt (parameterWrites stamp.params (head :: tail)) (head :: tail) m.store state.store := by
      apply effect.within
      rintro r mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨head.2.ref, .head _, by rw [eq], by rw [eq]; exact List.prefix_append _ _⟩
    cases n with
    | zero => exact Executes.out _ _
    | succ k =>
      exact Executes.pure ⟨rfl, frame.overwrite effect (.inr ok), ⟨[], rfl, rfl⟩, rfl, Confined.ofOverwrites allowed⟩

/-- A load waiting on the written field stays typed, and the argument
borrowed for reading is preserved exactly, even in the same cell. -/
example (ok : checkProgram pairs = .ok ()) (free : structFree pairs "stamp" = true) {out}
    (checked : (checkExprAs pairs false (.call "stamp" pairArgs)).run start = .ok (.noneType, out))
    (fuel : Nat) (m : Machine) (frame : ScalarFrameAt true pairs m.store start.vars outer)
    {fs} (slot : m.store[0]? = some (.struct "Outer" fs)) (pending : OperandAt m.store .int (.loc first)) :
    Executes (evalCall pairs fuel outer (.call "stamp" pairArgs) [] [] [] false) m (fun _ store =>
      partAt store right = partAt m.store right ∧ OperandAt store .int (.loc first)) := by
  refine (evalCall_fields (fd := stamp) false ok free rfl rfl checked ?_ ?_ frame (stamps ok fuel)).weaken ?_
  · intro a mem
    simp [pairArgs] at mem
    rcases mem with rfl | rfl <;>
      exact ⟨paramState ⟨.mutable, "p", .struct "Outer"⟩, .struct "Pair",
        .place (steps := [.field _]) rfl rfl (.inr (.inr rfl)) (.inl ⟨"Outer", rfl⟩) rfl⟩
  · intro p mem
    simp [stamp, pairParams] at mem
    rcases mem with rfl | rfl
    · exact .inl ⟨.inr ⟨rfl, rfl⟩, rfl⟩
    · exact .inl ⟨.inl ⟨rfl, "Pair", rfl⟩, rfl⟩
  · rintro _ store ⟨-, -, -, effect⟩
    refine ⟨(effect.structChange slot).kept right.path ?_, pending.overwrite effect⟩
    change ∀ r ∈ [left], ¬ Overlaps r right
    simp [Overlaps, left, right, List.cons_prefix_cons]

private def pair (a b : Int) : Value := .struct "Pair" [("a", .int a), ("b", .int b)]
private def machine : Machine :=
  ⟨#[.struct "Outer" [("left", pair 1 2), ("right", pair 3 4)]], #[], 100⟩

private def run (callee : Name) (discard : Bool) :=
  let (result, last) := (evalCall pairs 100 outer (.call callee pairArgs) [] [] [] discard).run machine
  (result.toOption, partAt last.store left, partAt last.store right, pendingValue last.store (.load (.loc first)))

#guard run "stamp" false matches (some (.value .none), _, _, .value (.int 7))
#guard run "relay" false matches (some (.value (.int 7)),
  some (.struct "Pair" [("a", .int 7), ("b", .int 4)]),
  some (.struct "Pair" [("a", .int 3), ("b", .int 4)]), .value (.int 7))
#guard run "relay" true matches (some (.value .none),
  some (.struct "Pair" [("a", .int 7), ("b", .int 4)]),
  some (.struct "Pair" [("a", .int 3), ("b", .int 4)]), .value (.int 7))

end MojoGrimoireTest.Soundness.FieldCall
