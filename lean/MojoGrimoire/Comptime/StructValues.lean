import MojoGrimoire.Comptime.Reached

/-!
The values of the structs of the program that evaluation at compile time gives,
as expressions that make them again.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The initializer of the struct `x`, with the fields `fields`, that takes a
value for each of them. No code of the program calls it. -/
def madeInit (x : Name) (fields : List (Name × Ty)) : FunDecl :=
  { name := "__init__", result := .noneType
    params := ⟨.out, "self", .struct x⟩ :: ⟨.read, "$made", .struct madeMark⟩ ::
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
  let has := (sd.replacedInits ++ sd.init.toList).any isMadeInit
  unless has do
    unless out.structs.any (·.name == madeMark) do
      let mark : StructDecl :=
        { name := madeMark, fields := [], copying := .implicit, fieldwiseInit := true, init := none
          deinit := none, methods := [], conformances := ["ImplicitlyCopyable"] }
      modify fun st => { st with out := { st.out with structs := st.out.structs ++ [mark] } }
    let made := madeInit x sd.fields
    let before := sd.earlierInits.length
    let sd := { sd with implicitInits := sd.implicitInits.map fun k => if k ≥ before then k + 1 else k }
    -- The numbers of the tasks and of the implicit initializers count the
    -- ones before: the new one stands after them all.
    setStruct i <| match sd.init with
      | none => { sd with init := some made }
      | some _ =>
        let (inits, others) := sd.replacedInits.partition (·.name == "__init__")
        { sd with replacedInits := inits ++ others ++ [made] }
    if sd.init.isSome then
      modify fun st =>
        let key (key : Name) := if key.startsWith (x ++ ".") then countedKey st.out key else key
        { st with out := { st.out with
          defaults := st.out.defaults.map fun (k, ds) => (key k, ds)
          markers := st.out.markers.map fun (k, m) => (key k, m) } }
  pure (.call x args)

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
