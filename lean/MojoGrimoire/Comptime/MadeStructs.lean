import MojoGrimoire.Comptime.Request
import MojoGrimoire.Comptime.VectorTypes
import MojoGrimoire.Parse.DTypeSource

/-!
Values of structs that compile-time code puts into the program.

A value of compile time runs no initializer of the program where it is used:
a struct gets one more, which takes a value for each field. The same makes the
values of `DType`, whose struct has no initializer that a program can call
(`MojoGrimoire.Parse.dtypeSource`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The initializer of the struct `x`, with the fields `fields`, that takes a
value for each of them. No code of the program calls it. `self` is the type of its result (`ownType`). -/
def madeInit (x : Name) (fields : List (Name × Ty)) (self : Ty := .struct x) : FunDecl :=
  { name := "__init__", result := .noneType
    params := ⟨.out, "self", self⟩ :: ⟨.read, "$made", .struct madeMark⟩ ::
      fields.map fun (f, t) => ⟨.owned, "$" ++ f, t⟩
    body := if fields.isEmpty then [.pass] else
      fields.map fun (f, _) => .assign (.field (.var "self") f) (.transfer (.var ("$" ++ f))) }

/-- Whether destroying a value of the type `t` runs a destructor that the
program `p` declares, its fields `n` structs deep. -/
def runsDestructor (p : Program) : Nat → Ty → Bool
  | 0, _ => true
  | n + 1, .struct s => (findStruct p s).any fun sd => sd.deinit.isSome || sd.fields.any (runsDestructor p n ·.2)
  | n + 1, .list t | n + 1, .array t _ => runsDestructor p n t
  | _, _ => false

/-- The value of the type with cases `t` whose struct has these fields
(`StructDecl.withCases`), as a call of its case with what that holds (#1810). -/
def makeCase (t : CaseType) (fields : List (Name × Expr)) : Option Expr := do
  let .int k ← fields.lookup tagField | none
  let (c, _) ← t.cases[k.toNat]?
  let held := (List.range fields.length).filterMap fun i => fields.lookup (caseField c i)
  if !t.union then return .place (.field (.var t.name) c)
  pure (.method (.var t.name) c (held.flatMap fun | .list _ es => es | _ => []))

/-- Gives a value of the struct `x` of the program with these fields. It runs
no initializer that the program declares: a struct with one gets another for
this (`madeInit`), and so does one whose values have a destructor to run, since
a call then tells a constant from another value (`madeConstant`). A value of a
type with cases is made by its case (`makeCase`). -/
def makeStruct (x : Name) (fields : List (Name × Expr)) : M Expr := do
  let out := (← get).out
  let i := out.structs.findIdx (·.name == x)
  let some sd := out.structs[i]? | outside "a struct that is not there"
  if let some e := (out.cases.find? (·.name == x)).bind (makeCase · fields) then return e
  if sd.fieldwiseInit && sd.init.isNone && !runsDestructor out 100 (.struct x) then return .call x (fields.map (·.2))
  let args := .call madeMark [] :: fields.map (·.2)
  let has := (writtenInits sd).any isMadeInit
  unless has do
    unless out.structs.any (·.name == madeMark) do
      let mark : StructDecl :=
        { name := madeMark, fields := [], copying := .implicit, fieldwiseInit := true, init := none
          deinit := none, methods := [], conformances := ["ImplicitlyCopyable"] }
      modify fun st => { st with out := { st.out with structs := st.out.structs ++ [mark] } }
    let _ ← addInit x (madeInit x sd.fields (ownType (← get).source x))
  pure (.call x args)

/-- The value `e` of `DType` as the running program has it. One that is not
known is so there too. -/
def runningDType (r : Reader) (e : Expr) : M Expr := do
  unless (← sourceStruct? "DType").any isLibraryDType do outside "a value of `DType`"
  let x ← requestStruct r "DType" []
  match knownMember? e with
  | some (_, n) => makeStruct x [(dtypeField, .num (.ofInt (.int .uint8) n))]
  | none => symbolFor (norm (← get).table false e) dtypeTy

/-- The number of lanes `e` as the running program has it, a value of
`SIMDLength`. -/
def runningLength (r : Reader) (e : Expr) : M Expr := do
  unless (← sourceStruct? "SIMDLength").any isLibraryLength do outside "a number of lanes as a value"
  pure (.call (← requestStruct r "SIMDLength" []) [e])

/-- The field `k` of the value `e` of the type `t`, when `e` shows it. -/
def shownField? (prog : Program) (e : Expr) (t : Ty) (k : Name) : Option (Expr × Ty) := do
  let .struct x := t | none
  let .call f args := e | none
  guard (f == x)
  let sd ← findStruct prog x
  let args := match args with
    | .call m [] :: rest => if m == madeMark then rest else args
    | args => args
  guard (args.length == sd.fields.length)
  let i ← sd.fields.findIdx? (·.1 == k)
  pure (← args[i]?, (← sd.fields[i]?).2)

end MojoGrimoire.Comptime
