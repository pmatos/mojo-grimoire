import MojoGrimoireProofs.Soundness.FieldArguments
import MojoGrimoireProofs.Soundness.ScalarParamState

/-! Passing a pair's fields through a mutable parameter. -/
namespace MojoGrimoireTest.Soundness.FieldArguments
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def params : List Param := [⟨.mutable, "a", .int⟩, ⟨.read, "copy", .int⟩, ⟨.mutable, "b", .int⟩]
private def pairs : Program :=
  ⟨[⟨"Pair", [("a", .int), ("b", .int)], .none, true, none, none, [], [], false, []⟩,
    ⟨"Outer", [("left", .struct "Pair"), ("right", .struct "Pair")], .none, true, none, none, [], [], false, []⟩],
    [{name := "offset", params := params, result := .noneType, body := []},
     {name := "main", params := [], result := .noneType, body := []}], []⟩

private def caller : FunDecl :=
  {name := "relay", params := [⟨.mutable, "p", .struct "Pair"⟩], result := .noneType, body := []}
private def start := funStart pairs caller .flow
private def field (f : Name) : Expr := .place (.field (.var "p") f)
private def args := [field "a", field "a", field "b"]

private def validate (s : MojoGrimoire.Check.State) (ps : List Param) (es : List Expr) :=
  (do
    let locs ← locationArgs pairs ps es
    let _ ← checkArgs pairs .call "f" .call ps es ps.length es.length
    checkExclusive locs).run s

#guard (checkExprAs pairs false (.call "offset" args)).run start matches .ok (.noneType, _)
#guard validate start params [field "a", field "b", field "a"] matches .error (.argumentExclusivity _)
#guard validate {start with vars := [paramState ⟨.read, "p", .struct "Pair"⟩]} params args matches
  .error (.immutablePlace _)

/-- The middle argument is copied from the field passed mutably on
the left. Old cells retain the exact borrow paths after binding. -/
example {out} (checked : (checkExprAs pairs false (.call "offset" args)).run start = .ok (.noneType, out))
    (m : Machine) (env : Env) (fuel : Nat)
    (frame : ScalarFrameAt true pairs m.store start.vars env) :
    Executes (do
      let ps ← evalArgs pairs fuel env params args
      let actual ← loadArgs pairs fuel env ps
      bindParams pairs fuel params actual) m
      (fun inner store => ParamCellsAt true pairs params store inner ∧ Overwrites [] m.store store ∧
        ∀ q b, (q, b) ∈ params.zip inner → b.2.ref.loc < m.store.size →
          ∃ a, (a, q) ∈ args.zip params ∧ FieldOrigin pairs start.vars env (a, q) b.2.ref) := by
  refine bindCheckedFields (sig := ⟨none, params, .noneType, none, false⟩) frame ?_ ?_ rfl checked
  · intro a mem
    simp [args] at mem
    rcases mem with rfl | rfl <;>
      exact ⟨paramState ⟨.mutable, "p", .struct "Pair"⟩, .int,
        .place (steps := [.field _]) rfl rfl (.inr (.inr rfl)) (.inl ⟨"Pair", rfl⟩) rfl⟩
  · intro p mem
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .inl ⟨.inr ⟨rfl, rfl⟩, rfl⟩
    · exact .inr ⟨rfl, .inl rfl⟩
    · exact .inl ⟨.inr ⟨rfl, rfl⟩, rfl⟩

private def pairTy := Ty.struct "Pair"
private def readPair (x : Name) : Param := ⟨.read, x, pairTy⟩
private def mutPair : Param := ⟨.mutable, "w", pairTy⟩
private def mutInt : Param := ⟨.mutable, "i", .int⟩
private def outer := {start with vars := [paramState ⟨.mutable, "p", .struct "Outer"⟩]}
private def nested (part : Name) : Expr := .place (.field (.field (.var "p") part) "a")

#guard validate start [mutPair] [.place (.var "p")] matches .ok _
#guard validate outer [readPair "x", readPair "y"] [field "left", field "left"] matches .ok _
#guard validate outer [mutPair, mutInt] [field "left", nested "right"] matches .ok _
#guard validate outer [mutPair, mutInt] [field "left", nested "left"] matches .error (.argumentExclusivity _)
#guard validate outer [readPair "x", mutInt] [field "left", nested "left"] matches .error (.argumentExclusivity _)
#guard validate outer [mutInt, readPair "x"] [nested "left", field "left"] matches .error (.argumentExclusivity _)

/-- The location check itself precludes a mutable borrow of a pair
alongside a mutable borrow of its field, even when the caller's pair
is bound below the root of a cell. -/
example {locs mid checked out} {env : Env} (base : Ref)
    (lookup : env.lookup "p" = some ⟨base, false, pairTy, false⟩)
    (frame : CellsApart start.vars env)
    (located : (locationArgs pairs [mutPair, mutInt] [.place (.var "p"), field "a"]).run start = .ok (locs, mid)) :
    (checkExclusive locs).run checked ≠ .ok ((), out) := by
  intro ok
  have one : FieldOrigin pairs start.vars env (.place (.var "p"), mutPair)
      ⟨base.loc, base.path ++ []⟩ :=
    .direct (v := paramState ⟨.mutable, "p", pairTy⟩) rfl rfl (.inr (.inr rfl)) lookup (.inr rfl) rfl (fun _ => rfl)
  have two : FieldOrigin pairs start.vars env (field "a", mutInt)
      ⟨base.loc, base.path ++ [.field "a"]⟩ :=
    .direct (v := paramState ⟨.mutable, "p", pairTy⟩) rfl rfl (.inr (.inr rfl)) lookup (.inr rfl) rfl (fun _ => rfl)
  have apart := fieldArgumentsApart located ok frame
  have read := (List.pairwise_cons.mp apart).1 _ (.head _) _ _ one two
    ⟨rfl, .inl (by rw [List.append_nil]; exact List.prefix_append _ _)⟩
  cases read.1

private def borrowed : Env := [("p", ⟨⟨0, [.field "left"]⟩, false, pairTy, false⟩)]
private def pairValue : Value := .struct "Pair" [("a", .int 1), ("b", .int 2)]
private def machine : Machine :=
  ⟨#[.struct "Outer" [("left", pairValue), ("right", .uninit)]], #[], 100⟩

private def bindRefs (env : Env) (ps : List Param) (es : List Expr) : Option (List Ref) :=
  let call := do
    let pending ← evalArgs pairs 100 env ps es
    let actual ← loadArgs pairs 100 env pending
    bindParams pairs 100 ps actual
  (call.run machine).1.toOption.map (·.map (·.2.ref))

-- The two borrows keep their common prefix. Only the copy gets a fresh cell.
#guard bindRefs borrowed params args ==
  some [⟨0, [.field "left", .field "a"]⟩, ⟨1, []⟩, ⟨0, [.field "left", .field "b"]⟩]
#guard bindRefs borrowed [readPair "x", readPair "y"] [.place (.var "p"), .place (.var "p")] ==
  some [⟨0, [.field "left"]⟩, ⟨0, [.field "left"]⟩]

-- A borrowed scalar parameter is itself forwarded at its full path.
private def scalar := {start with vars := [paramState mutInt]}
#guard validate scalar [mutInt] [.place (.var "i")] matches .ok _
#guard bindRefs [("i", ⟨⟨0, [.field "left", .field "a"]⟩, false, .int, false⟩)] [mutInt] [.place (.var "i")] ==
  some [⟨0, [.field "left", .field "a"]⟩]

end MojoGrimoireTest.Soundness.FieldArguments
