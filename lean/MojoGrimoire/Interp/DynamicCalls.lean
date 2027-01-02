import MojoGrimoire.Check.Inlining
import MojoGrimoire.Check.LibraryForeign
import MojoGrimoire.Core.Dynamic
import MojoGrimoire.Interp.Foreign
import MojoGrimoire.Interp.InputCalls

/-!
What the operations on a library that a program opened do
(`MojoGrimoire.Check.dynamicSig`, #2506), and a call of the function at an address,
which such a library gave.

An address stands for a C function by its name, or for a function that the program
exports. So the call finds out only when it runs what it calls. It passes its
arguments as `external_call` does (`callForeign`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the library with the word `library` has the name `x`. -/
def inLibrary (library : Int) (x : Name) : EvalM Bool := do
  let some l := Library.ofNumber? library | throw (.outside "a library that is not open")
  let some has := l.has? (uptoZero x) | throw (.outside s!"whether a library of the program has the name `{x}`")
  pure has

/-- The numbers among the names of the C libraries that a program may read before anything changes them, each
with its bytes, which are zero at first. -/
def dataNames : List (Name × Nat) := [("signgam", 4)]

/-- The address of the name `x` in the library with the word `library`, or 0 when it is not
there. The program's own comes before its libraries', if it is exported. -/
def symbolAddress (prog : Program) (library : Int) (x : Name) : EvalM Nat := do
  if !(← inLibrary library x) then return 0
  let x := uptoZero x
  let own := if Library.ofNumber? library == some .program then (exports prog).find? (·.2 == x) else none
  let f := (own.map (·.1)).getD (foreignName x)
  let known := ((← foreignState).functions.lookup f).isSome
  let address ← functionAddress f
  if let (false, none, some n) := (known, own, dataNames.lookup x) then
    writeMemory address (.mk (.replicate n 0))
  pure address

/-- The value of the call `f` with the arguments `args`. A call by a name that is not in the library
ends the run at once, with no destructor, and what C still keeps of its output is lost. -/
def dynamicResult (prog : Program) (f : Name) (args : List Value) : EvalM Value := do
  match f, args.filterMap (·.whole?), args.getLast? with
  | "$libraryOpen", [flags], _ =>
    let (.string path) := args.headD .none | stuck "a path that is no text"
    match ← onSystem fun s => .done (s.openLibrary path flags, s) with
    | .ok (.opened l) => pure (.int l.number)
    | .ok (.failed reason) => throw (raiseText reason)
    | .ok (.outside what) => throw (.outside what)
    | .error _ => stuck "an opening with no answer"
  | "$libraryHas", [library], some (.string x) => .bool <$> inLibrary library x
  | "$librarySymbol", [library], some (.string x) =>
    let address ← symbolAddress prog library x
    if address == 0 then
      changeForeign fun s => { s with output := .empty }
      fail (.raised s!"symbol not found: {uptoZero x}")
    pure (.int address)
  | "$libraryClose", [_], _ => pure .none
  | _, _, _ => stuck s!"unknown operation {f} on a library"

/-- What the exported function `fd` of the program gives for a result of the type `t`, when C calls
it with the numbers `args` in the registers. `call` calls a function of the program. -/
def callExported (prog : Program) (call : FunDecl → List Arg → EvalM Result) (fd : FunDecl) (t : Ty)
    (args : List Number) : EvalM Value := do
  let outside {α : Type} : EvalM α := throw (.outside s!"such a call of the exported function `{baseName fd.name}`")
  let ps := fd.params.filter (·.conv != .out)
  let some kinds := argumentKinds prog ((foreignKinds prog fd.result).getD []) (ps.map (·.ty)) | outside
  let (values, _) ← (ps.zip kinds).foldlM (init := (([] : List Arg), args)) fun (values, left) (p, kinds) => do
    let some taken := resultRegisters left kinds | outside
    let some v := foreignResult prog p.ty taken | outside
    pure (.temp (← alloc v) :: values, taken.foldl List.erase left)
  let .value v ← call fd values.reverse | outside
  let some made := foreignKinds prog fd.result | outside
  let some v := foreignResult prog t (← foreignNumbers prog made fd.result v) | outside
  pure v

/-- The value of the type `t` that a program takes of a C function that `run` calls for a result of
a given type. A function comes back as its address, and is the one that is there. -/
def withFunctionResult (t : Ty) (run : Ty → EvalM Value) : EvalM Value := do
  let .fn .. := t | run t
  let some address := (← run (.num (.int .uint64))).whole? | stuck "an address that is no number"
  let found := (← foreignState).functions.find? (·.2 == address.toNat)
  pure (.fn ((found.map (·.1)).getD (foreignName s!"no function at {address}")))

/-- Calls the C function `f` as `callForeign` does. If `f` is `addressedFunction`, the first of the
values `args` is the address of the function to call. -/
def callLibrary (prog : Program) (call : FunDecl → List Arg → EvalM Result) (f : Name) (fixed : Option Nat) (t : Ty)
    (ts : List Ty) (args : List Value) : EvalM Value :=
  withFunctionResult t fun t => do
    if f != addressedFunction then return ← callNamed f fixed t ts args
    let some address := (args.head?.bind (·.whole?)) | stuck "a call of a function at no address"
    let some (g, _) := (← foreignState).functions.find? (·.2 == address.toNat)
      | throw (.outside "a call of an address where no function is")
    let (ts, args) := (ts.drop 1, args.drop 1)
    if let some f := foreignFunction? g then return ← callNamed f none t ts args
    let some fd := findCallee prog g | stuck s!"unknown function {g}"
    let some kinds := (foreignKinds prog t).bind (argumentKinds prog · ts) | throw (.outside s!"such a call of `{g}`")
    let numbers ← (kinds.zip (ts.zip args)).mapM fun (kinds, t, v) => foreignNumbers prog kinds t v
    callExported prog call fd t numbers.flatten
where
  /-- Calls the C function `f`. The search for a name needs the functions of the program. -/
  callNamed (f : Name) (fixed : Option Nat) (t : Ty) (ts : List Ty) (args : List Value) : EvalM Value := do
    if f != "dlsym" then return ← callForeign prog call f fixed t ts args
    let some kinds := (foreignKinds prog t).bind (argumentKinds prog · ts) | throw (.outside "such a call of `dlsym`")
    let numbers ← (kinds.zip (ts.zip args)).mapM fun (kinds, t, v) => foreignNumbers prog kinds t v
    let library :: name :: _ := numbers.flatten | throw (.outside "too few arguments of `dlsym`")
    let some x := String.fromUTF8? (← readToZero name.bits 65536) | throw (.outside "a name that is no text")
    let found ← symbolAddress prog ((Number.ofBits (.int .int) library.bits).toInt?.getD 0) x
    let some v := foreignResult prog t [.ofInt (.int .uint64) found] | throw (.outside "such a call of `dlsym`")
    pure v

end MojoGrimoire.Interp
