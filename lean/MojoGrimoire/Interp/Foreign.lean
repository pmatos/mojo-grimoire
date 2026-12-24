import MojoGrimoire.Interp.Operand
import MojoGrimoire.Interp.ForeignMemory
import MojoGrimoire.Core.SystemCall

/-!
Calls of C functions (#1907), and what those do that take and give numbers.
`MojoGrimoire.Interp.ForeignMemory` has those that read and write memory, and
`MojoGrimoire.Interp.SystemCall` what the system does, which a program may also
call itself. A function that is in none of them is outside the subset.

C takes the low bits of a number that is wider than what the function
declares, and a program takes the low bits of a wider result. The other way
round the upper bits are not defined, so such a call is outside the subset
(`tests/sweep/c-calls/README.md`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The numbers that the value `v` of the type `t` passes to a C function, where
`fuel` bounds the depth of its parts: those of its fields for a struct, those of
its elements for an array, the address for a pointer, and nothing for `None`. -/
def foreignNumbers (prog : Program) : Nat → Ty → Value → EvalM (List Number)
  | _, .listIter t (.pointer ..), v => do pure [.int (.ofInt .uint64 (← pointerAddress t v))]
  | _, _, .none => pure []
  | _, _, .bool b => pure [.bool b]
  | n + 1, .struct s, .struct _ fs => do
    let some sd := prog.structs.find? (·.name == s) | stuck s!"unknown struct {s}"
    pure (← (sd.fields.zip fs).mapM fun ((_, t), (_, v)) => foreignNumbers prog n t v).flatten
  | n + 1, .array t _, .list vs _ => do pure (← vs.toList.mapM (foreignNumbers prog n t)).flatten
  | _, _, v => match v.number? with
    | some x => pure [x]
    | none => throw (.outside "an argument of a C function that is no number and no address")

/-- The number `x` as a C function takes it that declares an integer of the
kind `k`, unless `x` is narrower. -/
def foreignInt (k : IntKind) : Number → Option Int
  | .int x => if k.width ≤ x.kind.width then some (ScalarInt.ofInt k x.toInt).toInt else none
  | _ => none

/-- The value of the type `t` that a program takes of the results `rs` of a C
function, each an integer of a kind, and what it leaves of them. `fuel` bounds
the depth of the fields of a struct. -/
def foreignResult (prog : Program) : Nat → Ty → List (IntKind × Int) → Option (Value × List (IntKind × Int))
  | _, .noneType, rs => some (.none, rs)
  | _, .bool, (_, n) :: rs => some (.bool (n % 2 != 0), rs)
  | _, .num (.int j), (k, n) :: rs =>
    if j.width ≤ k.width then some (integerValue j (ScalarInt.ofInt j n).toInt, rs) else none
  | _, .listIter _ (.pointer ..), (k, n) :: rs =>
    if k.width == 64 then some (.pointer (.address (n % 2 ^ 64).toNat), rs) else none
  | fuel + 1, .struct s, rs => do
    let sd ← prog.structs.find? (·.name == s)
    let (fs, rs) ← sd.fields.foldlM (init := (([] : List (Name × Value)), rs)) fun (fs, rs) (f, t) => do
      let (v, rs) ← foreignResult prog fuel t rs
      pure (fs ++ [(f, v)], rs)
    pure (.struct s fs, rs)
  | _, _, _ => none

/-- The magnitude of the integer `n` of the kind `k`. The lowest one has none,
and gives itself. -/
def magnitude (k : IntKind) (n : Int) : List (IntKind × Int) :=
  [(k, (ScalarInt.ofInt k n.natAbs).toInt)]

/-- The letter `c` of the ASCII letters from `first` on as the one from `to`
on, and any other character as it is. The C functions take a byte or -1. -/
def shiftLetter (first to : Int) (c : Int) : EvalM ForeignResult := do
  if c < -1 || c > 255 then throw (.outside "a character that is no byte, given to a C function")
  pure [(.int32, if first ≤ c && c < first + 26 then c - first + to else c)]

/-- Runs a call of the system with the numbers `args` for the registers
`registers`, and gives its result. A call that reads a register which the
program does not set is outside the subset. -/
def runSystemCall (registers : List String) (args : List Number) : EvalM ForeignResult := do
  let given := registers.zip args
  let some n := (given.lookup "rax").bind (foreignInt .int32)
    | throw (.outside "a call of the system whose number is of less than 32 bits")
  let some (ks, call) := systemCall n | throw (.outside s!"the system call {n}")
  let some ns := (systemRegisters.tail.zip ks).mapM fun (r, k) => (given.lookup r).bind (foreignInt k)
    | throw (.outside s!"the system call {n} with fewer arguments, or shorter ones, than the system reads")
  return [(.int64, ← call ns)]

/-- Runs the C function `f` with the numbers `args`, and gives its results.
Numbers past those that `f` takes are ignored. -/
def runForeign (f : Name) (args : List Number) : EvalM ForeignResult := do
  let take (ks : List IntKind) : EvalM (List Int) := do
    if args.length < ks.length then throw (.outside s!"too few arguments of the C function `{f}`")
    let some ns := (ks.zip args).mapM fun (k, x) => foreignInt k x
      | throw (.outside s!"an argument of the C function `{f}` that is not what C declares")
    pure ns
  if let some registers := systemCall? f then return ← runSystemCall registers args
  match f with
  | "abs" => return magnitude .int32 ((← take [.int32]).headD 0)
  | "labs" | "llabs" => return magnitude .int64 ((← take [.int64]).headD 0)
  | "toupper" => shiftLetter 97 65 ((← take [.int32]).headD 0)
  | "tolower" => shiftLetter 65 97 ((← take [.int32]).headD 0)
  | "ldiv" | "lldiv" =>
    let [a, b] ← take [.int64, .int64] | return []
    if b == 0 || (b == -1 && a == IntKind.int64.bounds.lower) then throw (.outside "a division by 0 or out of range in C")
    return [(.int64, a.tdiv b), (.int64, a.tmod b)]
  | "srand" => do discard (take [.uint32]); return []
  | "usleep" => do discard (take [.uint32]); return [(.int32, 0)]
  | "close" => return [(.int32, orMinusOne (← closeDescriptor ((← take [.int32]).headD 0)))]
  | "lseek" =>
    let [d, n, how] ← take [.int32, .int64, .int32] | return []
    return [(.int64, orMinusOne (← seekIn d n how))]
  | "mmap" =>
    let [at_, n, protection, flags, d, offset] ← take [.int64, .int64, .int32, .int32, .int32, .int64] | return []
    return [(.int64, orMinusOne (← mapMemory at_ n protection flags d offset))]
  | "munmap" =>
    let [at_, n] ← take [.int64, .int64] | return []
    return [(.int32, orMinusOne (← unmapMemory at_ n))]
  | "madvise" =>
    let [at_, n, what] ← take [.int64, .int64, .int32] | return []
    return [(.int32, orMinusOne (← adviseMemory at_ n what))]
  | _ =>
    let some ks := memoryFunctions.lookup f | throw (.outside s!"the C function `{f}`")
    runOnMemory f (← take ks)

/-- The levels of structs in structs that a value has which a C function takes
or gives. -/
def foreignDepth : Nat := 100

/-- `pthread_create(tid, attributes, f, x)`, where `f` is the function `fd` of the
program and `call` calls it: runs `f(x)` to its end, keeps what it gives for
`pthread_join`, and stores the number of the thread at `tid`. -/
def startThread (prog : Program) (call : FunDecl → List Arg → EvalM Result) (tid : Nat) (fd : FunDecl) (x : Int) :
    EvalM ForeignResult := do
  let outside {α : Type} : EvalM α := throw (.outside s!"a thread that runs `{baseName fd.name}`")
  let ps := fd.params.filter (·.conv != .out)
  if fd.raises || ps.length > 1 then outside
  let args ← ps.mapM fun p => do
    let some (v, _) := foreignResult prog foreignDepth p.ty [(.uint64, x)] | outside
    pure (.temp (← alloc v))
  let kept ← hide .none
  writeWords tid [kept]
  let .value v ← call fd args | outside
  let v ← match ← foreignNumbers prog foreignDepth fd.result v with
    | [.int n] => pure (if n.kind.width == 64 then .intLit n.toInt else .none)
    | _ => pure .none
  if let some r ← hidden? kept then writeRef r v
  pure [(.int32, 0)]

/-- Calls the C function `f` with the values `args` of the types `ts`, for a
result of the type `t`, where `call` calls a function of the program. -/
def callForeign (prog : Program) (call : FunDecl → List Arg → EvalM Result) (f : Name) (t : Ty) (ts : List Ty)
    (args : List Value) : EvalM Value := do
  let numbers (ts : List Ty) (vs : List Value) : EvalM (List Number) := do
    pure (← (ts.zip vs).mapM fun (t, v) => foreignNumbers prog foreignDepth t v).flatten
  let rs ← match f, args with
    | "pthread_create", [tid, attributes, .fn g, x] => do
      let some fd := findCallee prog g | throw (.outside "a thread that runs no function of the program")
      let [tid, _, x] ← numbers (ts.eraseIdx 2) [tid, attributes, x] | throw (.outside "such a call of `pthread_create`")
      let some [tid, x] := [tid, x].mapM (foreignInt .uint64) | throw (.outside "such a call of `pthread_create`")
      startThread prog call tid.toNat fd x
    | _, _ => runForeign f (← numbers ts args)
  let some (v, _) := foreignResult prog foreignDepth t rs
    | throw (.outside s!"a result of the C function `{f}` that is not what C declares")
  pure v

end MojoGrimoire.Interp
