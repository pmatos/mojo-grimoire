import MojoGrimoire.Check.ElaborationDeinitBody
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.Destructor
import MojoGrimoire.Soundness.RunMain

/-!
The results about destruction, used together on elaborated destructors.
Destructors whose bodies are `pass` statements are safe at every fuel:
the drops that their elaboration puts before the body each find a
complete field, whose own destructor is safe with less fuel. One program
shows that a relation of complete values exists for which destroying its
values is safe, and another that the fields die in their order, as in the
reference compiler.
-/

namespace MojoGrimoireTest.Soundness.Destructors

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness
open ReceiverPreservation PassBodyPreservation

/-- A block of `pass` statements changes nothing. -/
theorem execPasses {prog : Program} {refs : Bool} {env : Env} : ∀ (k fuel : Nat) (m : Machine),
    Executes (execBlock prog fuel refs env (List.replicate k Stmt.pass)) m
      (fun env' store => env' = env ∧ store = m.store)
  | _, 0, _ => by rw [execBlock]; exact Executes.out _ _
  | 0, n + 1, _ => by simp only [List.replicate_zero, execBlock]; exact Executes.pure ⟨rfl, rfl⟩
  | k + 1, n + 1, m => by
    simp only [List.replicate_succ, execBlock]
    refine Executes.bind (q := fun env' store => env' = env ∧ store = m.store) ?_ ?_
    · cases n with
      | zero => rw [execStmt]; exact Executes.out _ _
      | succ n => rw [execStmt]; exact (Executes.pure ⟨rfl, rfl⟩).nested 1
    · rintro _ s ⟨rfl, same⟩
      exact (execPasses k n s).weaken fun _ _ ⟨a, b⟩ => ⟨a, b.trans same⟩

/-- Destructors of `pass` statements are safe at every fuel. -/
theorem passDestructors {prog : Program} {W : Ty → Value → Prop} (rel : Wholes (elabProgram prog) W)
    (pass : ∀ sd ∈ prog.structs, ∀ body, sd.deinit = some body → ∃ k, body = passes k)
    (distinct : ∀ sd ∈ prog.structs, (sd.fields.map (·.1)).Nodup) (fuel : Nat) :
    SafeDestructors (elabProgram prog) W fuel := by
  induction fuel with
  | zero => exact fun _ _ _ _ _ _ lt => absurd lt (by omega)
  | succ fuel ih =>
    intro s sd body found deinit n lt m loc v slot whole
    have lowered := found
    rw [DeclPreservation.findStruct_eq] at lowered
    obtain ⟨src, source, rfl⟩ := Option.map_eq_some_iff.mp lowered
    obtain ⟨body, declared, rfl⟩ := Option.map_eq_some_iff.mp deinit
    have mem := (findStruct_some source).1
    obtain ⟨k, rfl⟩ := pass src mem body declared
    rw [elabDeinit_passes, EntryPreservation.drops_entry, drops_fields]
    refine (runBody_of_block (done := fun store => Spares [⟨loc, []⟩] m.store store)
      (post := fun env store => env = selfEnv s loc ∧ Spares [⟨loc, []⟩] m.store store)
      (ret := fun _ _ => False) n (fun j eq => ?_) (fun j env t eq ⟨same, spares⟩ => ?_)).weaken
      fun _ _ h => h.elim (·.2) (·.elim)
    · refine destructorEntry (guarded := fun _ => false) rel j found slot whole ?_ ?_ (ih.mono (by omega))
        fun i le t cleared => ?_
      · exact fun f mem => dropped_typed (elabStruct prog src) f (List.mem_filter.mp mem).1
      · exact (dropped_nodup src (distinct src mem)).sublist List.filter_sublist
      · refine (execPasses k i t).weaken fun _ store ⟨env, same⟩ => ?_
        subst same
        refine ⟨env, cleared.spares.size, fun q w part away => ?_⟩
        refine cleared.spares.parts q w part fun r inFields => ?_
        obtain ⟨f, -, rfl⟩ := List.mem_map.mp inFields
        exact .inl ((away _ (.head _)).resolve_right fun d => d.1 List.nil_prefix)
    · subst same
      refine (destroyOwnedDue (by simp [selfEnv]) (by simp [selfEnv])).weaken fun _ _ cleared => ?_
      exact (spares.trans cleared.spares).mono (by simp [selfEnv])

private def leaf : StructDecl := ⟨"D", [("id", .int)], .none, true, none, some [.pass], [], [], false⟩

private def pair : StructDecl :=
  ⟨"Pair", [("a", .struct "D"), ("b", .struct "D")], .none, true, none, some [.pass, .pass], [], [], false⟩

private def program : Program := {structs := [leaf, pair], funs := []}

private def leafValue (n : Int) : Value := .struct "D" [("id", .int n)]

/-- The complete values of the program. -/
private inductive Whole : Ty → Value → Prop where
  | int (n : Int) : Whole .int (.int n)
  | leaf (n : Int) : Whole (.struct "D") (leafValue n)
  | pair (a b : Int) : Whole (.struct "Pair") (.struct "Pair" [("a", leafValue a), ("b", leafValue b)])

private theorem wholes : Wholes (elabProgram program) Whole where
  initialized h := by cases h <;> rfl
  struct h := by cases h <;> exact ⟨_, rfl⟩
  fields h := by
    cases h with
    | leaf n => exact ⟨rfl, elabStruct program leaf, rfl, rfl, by simpa [elabStruct, leaf] using .int n⟩
    | pair a b => exact ⟨rfl, elabStruct program pair, rfl, rfl, by
      simp only [elabStruct, pair, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false]
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .leaf a
      · exact .leaf b⟩
  elems h := by cases h

/-- Destroying a `Pair`, whose destructor and whose fields' destructors
are `pass` statements, is safe at every fuel and spares the store. -/
example (fuel : Nat) (a b : Int) : Destroys (destroy (elabProgram program) fuel)
    (.struct "Pair" [("a", leafValue a), ("b", leafValue b)]) :=
  destroyComplete wholes fuel (passDestructors wholes
    (by simp only [program, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, leaf, pair,
          Option.some.injEq]
        exact ⟨fun _ h => ⟨1, h ▸ rfl⟩, fun _ h => ⟨2, h ▸ rfl⟩⟩)
    (by simp [program, leaf, pair]) fuel) (.pair a b)

private def printing : String :=
  "@fieldwise_init\nstruct D:\n    var id: Int\n\n    def __deinit__(deinit self):\n" ++
  "        print(\"drop\", self.id)\n\n\n" ++
  "@fieldwise_init\nstruct Pair:\n    var a: D\n    var b: D\n\n    def __deinit__(deinit self):\n" ++
  "        pass\n\n\n" ++
  "def main():\n    var p = Pair(D(1), D(2))\n    print(\"made\", p.b.id)\n    print(\"end\")\n"

#guard (parse printing).toOption.map (MojoGrimoire.Interp.run · 100) ==
  some (.finished ["made 2", "drop 1", "drop 2", "end"])

end MojoGrimoireTest.Soundness.Destructors
