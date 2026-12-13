import MojoGrimoire.Soundness.MixedCall

/-! Mutable siblings, delayed loads and an intervening call through the same borrow. -/
namespace MojoGrimoireTest.Soundness.MixedCall
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def q : Param := ⟨.mutable, "q", .struct "Pair"⟩
private def a : Param := ⟨.mutable, "a", .int⟩
private def b : Param := ⟨.mutable, "b", .int⟩
private def x : Param := ⟨.read, "x", .int⟩
private def y : Param := ⟨.read, "y", .int⟩
private def field (name : Name) : Expr := .place (.field (.var "q") name)
private def bump : FunDecl :=
  {name := "bump", params := [q], result := .int, body :=
    [.assign (.field (.var "q") "a") (.binary .add (field "a") (.int 1)), .ret (some (field "a"))]}
private def offset : FunDecl :=
  {name := "offset", params := [a, x, y, b], result := .int, body :=
    [.assign (.var "a") (.binary .add (.place (.var "a")) (.place (.var "x"))),
     .assign (.var "b") (.binary .add (.place (.var "b")) (.place (.var "y"))),
     .ret (some (.place (.var "a")))]}
private def next : Expr := .call "bump" [.place (.var "q")]
private def args (copy : Expr) := [field "a", copy, next, field "b"]
private def delayed := args (field "a")
private def computed := args (.binary .add (field "a") (.int 10))
private def relay : FunDecl :=
  {name := "relay", params := [q], result := .int, body := [.ret (some (.call "offset" delayed))]}
private def withTemp : FunDecl :=
  {name := "withTemp", params := [a, ⟨.read, "r", .struct "Pair"⟩, {x with conv := .owned}, b], result := .int,
   body := [.assign (.var "b") (.place (.field (.var "r") "a")), .ret (some (.place (.var "x")))]}
private def pairType : StructDecl :=
  ⟨"Pair", [("a", .int), ("b", .int)], .none, true, none, none, [], [], false, []⟩
private def prog : Program :=
  ⟨[pairType, ⟨"Outer", [("left", .struct "Pair"), ("right", .struct "Pair")], .none, true, none, none, [], [], false, []⟩],
    [bump, offset, relay, withTemp, {name := "main", params := [], result := .noneType, body := []}], []⟩
private def start := funStart prog relay .flow
private def temporary := args (.call "Pair" [.int 8, .int 9])

#guard checkProgram prog matches .ok ()
#guard (checkExprAs prog false next).run start matches .ok (.int, _)
#guard (checkExprAs prog false (.call "offset" delayed)).run start matches .ok (.int, _)
#guard (checkExprAs prog false (.call "offset" computed)).run start matches .ok (.int, _)
#guard (checkExprAs prog false (.call "offset" (args next))).run start matches .ok (.int, _)
#guard (checkExprAs prog false (.call "withTemp" temporary)).run start matches .ok (.int, _)
#guard (checkExprAs prog false (.call "offset" [field "a", field "a", next, field "a"])).run start
  matches .error (.argumentExclusivity _)
#guard (checkExprAs prog false (.call "bump" [.call "Pair" [.int 8, .int 9]])).run start
  matches .error (.immutablePlace _)

private def pair (i j : Int) : Value := .struct "Pair" [("a", .int i), ("b", .int j)]
private def machine : Machine :=
  ⟨#[.struct "Outer" [("left", pair 1 2), ("right", pair 3 4)]], #[], 100⟩
private def left : Ref := ⟨0, [.field "left"]⟩
private def env : Env := [("q", ⟨left, false, .struct "Pair", false⟩)]
private def run (name : Name) (actual : List Expr) :=
  let (result, last) := (evalCall prog 100 env (.call name actual) [] [] [] false).run machine
  (result.toOption, partAt last.store left, partAt last.store ⟨0, [.field "right"]⟩, last.store[1]?)

example : fieldWrites env delayed offset.params =
    [⟨0, [.field "left", .field "a"]⟩, ⟨0, [.field "left", .field "b"]⟩] := by rfl

#guard run "offset" delayed matches (some (.value (.int 4)),
  some (.struct "Pair" [("a", .int 4), ("b", .int 4)]),
  some (.struct "Pair" [("a", .int 3), ("b", .int 4)]), _)
#guard run "offset" computed matches (some (.value (.int 13)),
  some (.struct "Pair" [("a", .int 13), ("b", .int 4)]), _, _)
#guard run "offset" (args next) matches (some (.value (.int 5)),
  some (.struct "Pair" [("a", .int 5), ("b", .int 5)]), _, _)
#guard run "withTemp" temporary matches (some (.value (.int 2)),
  some (.struct "Pair" [("a", .int 2), ("b", .int 8)]), _,
  some (.struct "Pair" [("a", .uninit), ("b", .uninit)]))

#guard structFree prog "bump" && structFree prog "offset"

private theorem entry : start.vars = [paramState q] := by
  change bodyStates relay = _
  rw [bodyStates_of_no_out relay (by simp [relay, q])]
  rfl

private theorem borrowed {name : Name} (param : Name)
    (decl : fieldTy pairType name = some .int) :
    CheckedFieldArg prog start.vars (field name) ⟨.mutable, param, .int⟩ := by
  have ty := fieldOf_found (prog := prog) (s := "Pair") (by rw [findStruct_table]; rfl) decl
  refine ⟨.inl ⟨.inr ⟨rfl, rfl⟩, passedByValue_mutable _ rfl⟩, paramState q,
    .place (steps := [.field name]) (by rw [paramState_name]; rfl)
    (by rw [entry]; simp only [List.find?, paramState_name]; rfl)
    (.inr (.inr (paramState_mutable rfl))) (.inl ⟨"Pair", paramState_ty q⟩) ?_, ?_⟩
  · simp [typeOfPath, ty, paramState_ty, q, Except.toOption]
  · intro _
    rw [paramState_mutable (p := q) rfl]
    rfl

/-- The nested call uses the actual argument check to derive permission
to pass the whole of the already borrowed pair mutably. -/
private theorem bumpTyped {out} (free : structFree prog "bump" = true)
    (ok : (checkExprAs prog false next).run start = .ok (.int, out)) :
    ScalarTypedIn .mixed prog True start.vars next .int := by
  have c : ScalarCalleeAt MixedParam prog "bump" bump := by
    refine ⟨free, findCallee_direct rfl, .head _, ?_, rfl⟩
    intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨rfl, "Pair", rfl⟩
  refine (checkedMixedCall c (by rw [entry]; simp only [List.find?, paramState_name]; rfl) (.inl rfl)
    ?_ ?_ ok).strict ⟨rfl, rfl⟩
  · simp
  · intro e p mem
    simp [bump] at mem
    obtain ⟨rfl, rfl⟩ := mem
    exact .inl ⟨.inl ⟨.inr ⟨rfl, rfl⟩, passedByValue_mutable _ rfl⟩, paramState q, .struct "Pair",
      .place (steps := []) (by rw [paramState_name]; rfl) (by rw [entry]; simp only [List.find?, paramState_name]; rfl)
        (.inr (.inr (paramState_mutable rfl))) (.inl ⟨"Pair", paramState_ty q⟩)
        (by rw [paramState_ty]; rfl)⟩

/-- The only execution premise is the smaller-fuel body induction.
The outer and inner calls come from the expression induction, including
the pending load of the field the nested call can overwrite. -/
example {fuel out mid} (accepted : checkProgram prog = .ok ())
    (outerFree : structFree prog "offset" = true) (innerFree : structFree prog "bump" = true)
    (inner : (checkExprAs prog false next).run start = .ok (.int, mid))
    (ok : (checkExprAs prog false (.call "offset" delayed)).run start = .ok (.int, out))
    (bodies : ∀ fd ∈ prog.funs, FieldBlock prog fd fuel) :
    ScalarRunsAt prog (.borrowed accepted [left] fuel) start.vars env (.call "offset" delayed) .int := by
  have c : ScalarCalleeAt MixedParam prog "offset" offset := by
    refine ⟨outerFree, findCallee_direct rfl, .tail _ (.head _), ?_, rfl⟩
    intro p mem
    simp [offset] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact .inl (.inl rfl)
  have permission : FieldPermissions start.vars env [left] := by
    rw [entry]
    intro v mem _ d seen
    obtain rfl := List.mem_singleton.mp mem
    rw [paramState_name] at seen
    cases seen
    exact .head _
  have writable := borrowed (name := "a") "a" (fieldTy_some.mpr rfl)
  have copied : CheckedFieldArg prog start.vars (field "a") x := by
    obtain ⟨_, v, source, -⟩ := writable
    exact ⟨.inr ⟨rfl, .inl rfl⟩, v, source, by simp [x]⟩
  have typed : ScalarTypedIn .mixed prog True start.vars (.call "offset" delayed) .int := by
    refine .call (fd := offset) (args := delayed) c ?_ (.inl rfl) rfl ?_ ?_
    · rw [entry]; simp only [List.find?, paramState_name]; rfl
    · intro e p mem notDirect
      simp [offset, args, delayed] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd writable notDirect
      · exact absurd copied notDirect
      · exact bumpTyped innerFree inner
      · exact absurd (borrowed (name := "b") "b" (fieldTy_some.mpr rfl)) notDirect
    · obtain ⟨locs, _, _, state, located, _, exclusive⟩ :=
        checkExprAs_arguments (callSig_of_found c.free c.found) ok
      rw [funSig_params_noOut (fd := offset) (fun p mem => (c.params p mem).noOut)] at located
      refine ⟨?_, start, state, locs, rfl, located, exclusive⟩
      intro e p mem change
      simp [offset, args, delayed] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact writable
      · cases change
      · cases change
      · exact borrowed (name := "b") "b" (fieldTy_some.mpr rfl)
  refine (evalTypedMixed typed permission bodies ?_).1 (.inl rfl)
  intro S sd fd es site found
  cases site with
  | here => simp [findStruct_free outerFree] at found
  | arg mem under =>
    simp [delayed, args] at mem
    rcases mem with rfl | rfl | rfl
    · cases under
    · cases under with
      | here => simp [findStruct_free innerFree] at found
      | arg mem inner =>
        obtain rfl := List.mem_singleton.mp mem
        cases inner
    · cases under

end MojoGrimoireTest.Soundness.MixedCall
