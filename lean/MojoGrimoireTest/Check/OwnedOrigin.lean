import MojoGrimoire.Interp.Run

/-! Locating a result whose origin includes a temporary passed by value
does not read the value the call has destroyed (#1043). -/

namespace MojoGrimoireTest.Check.OwnedOrigin
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Elab

private def items : Ty := .list .int
private def literal : Expr := .list items [.int 1]
private def pass : FunDecl :=
  { name := "f", params := [⟨.owned, "a", items⟩], result := items,
    body := [.ret (some (.place (.var "a")))], origin := some ["a"] }
private def showItems : FunDecl :=
  { name := "show", params := [⟨.read, "a", items⟩], result := .noneType,
    body := [.print [.call "len" [.place (.var "a")]]] }
private def program (body : List Stmt) : Program :=
  { structs := [], funs := [pass, showItems, { name := "main", params := [], result := .noneType, body }] }
private def fresh : Expr := .call "f" [literal]
private def moved : Expr := .call "f" [.transfer (.var "x")]
private def wrapped : Expr := .withDrops fresh [] [] []
private def bind (e : Expr) : Stmt := .refDecl "r" e
private def showLen (x : Name) : Stmt := .expr (.call "show" [.place (.var x)])
private def dead (body : List Stmt) : Bool :=
  run (program body) 256 matches .rejected ⟨"main", .uninitializedUse _⟩

-- A bare call and either level of an unused binding leave nothing to read.
#guard run (program [.expr fresh, bind fresh, .refDecl "s" (.place (.var "r")), .print [.int 2]]) 256 ==
  .finished ["2"]
#guard dead [bind fresh, showLen "r"]
#guard dead [bind fresh, .refDecl "s" (.place (.var "r")), showLen "s"]
#guard dead [bind fresh, .assign (.var "r") literal]
#guard dead [bind fresh, .assign (.index (.var "r") (.int 0)) (.int 3)]
#guard dead [.discard fresh]
#guard dead [.expr (.call "show" [fresh])]

-- A single release wrapper keeps the location. A second wrapper
-- surrounds an operand read (Elab.Return).
#guard (checkProgramAs (program [bind wrapped]) true).isOk
#guard dead [bind wrapped, showLen "r"]
#guard dead [bind (.withDrops wrapped [] [] [])]

-- A transfer continues to name the caller's slot after reinitialization.
#guard run (program [.decl "x" items (some literal), bind moved,
    .assign (.var "x") (.list items [.int 2, .int 3]), showLen "r"]) 256 == .finished ["2"]

-- Start with a caller-owned list in location zero. Passing a literal gives
-- a distinct, empty location back. A transfer gives back location zero.
private def afterCall (e : Expr) (transfer : Bool) : Bool :=
  let env : Env := [("x", ⟨⟨0, []⟩, true, items, false, none⟩)]
  let start : Machine := ⟨#[.packed [.int 4]], #[], 256, Thunk.mk fun _ => [], none, [], none, {}, {}⟩
  match (evalRef (elabProgram (program [])) 256 env e).run start with
  | (.ok r, m) => r.path.isEmpty && (r.loc == 0) == transfer &&
      m.store[r.loc]?.any Value.empty && m.store[0]?.any (fun v => v.empty == transfer)
  | _ => false

#guard afterCall fresh false
#guard afterCall wrapped false
#guard afterCall moved true

-- `x.m()` copies its receiver. The destructor runs once before the result
-- is returned. The original x remains live and the reference names the copy.
private def receiver : StructDecl :=
  { name := "S", fields := [("n", .int)], copying := .implicit, fieldwiseInit := true,
    init := none, deinit := some [.print [.str "drop", .place (.field (.var "self") "n")]],
    methods :=
      [{ name := "m", params := [⟨.owned, "self", .struct "S"⟩], result := .struct "S",
         body := [.ret (some (.place (.var "self")))], origin := some ["self"] }] }

private def copyReturnsEmpty : Bool :=
  let env : Env := [("x", ⟨⟨0, []⟩, true, .struct "S", false, none⟩)]
  let start : Machine := ⟨#[.struct "S" [("n", .int 3)]], #[], 256, Thunk.mk fun _ => [], none, [], none, {}, {}⟩
  let ir := elabProgram { (program []) with structs := [receiver] }
  match (evalRef ir 256 env (.method (.var "x") "m" [])).run start with
  | (.ok r, m) => m.output == #["drop 3\n"] && r.loc != 0 && r.path.isEmpty &&
      m.store[r.loc]?.any Value.empty && m.store[0]?.any (fun v => !v.empty)
  | _ => false

#guard copyReturnsEmpty

end MojoGrimoireTest.Check.OwnedOrigin
