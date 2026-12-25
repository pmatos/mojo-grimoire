import MojoGrimoire.Interp.Operand
import MojoGrimoire.Interp.ForeignFiles
import MojoGrimoire.Interp.ForeignMath
import MojoGrimoire.Interp.ForeignSort
import MojoGrimoire.Interp.Marks
import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.SystemCall

/-!
Calls of C functions (#1907, #2086), and what those do that take and give
numbers. The other modules with `Foreign` in their name have those on memory,
texts, files and floating-point numbers, and `MojoGrimoire.Interp.SystemCall`
what the system does, which a program may also call itself. A function that is in
none of them is outside the subset.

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
  | _, .listIter t (.pointer ..), v => do
    let t := if t == foreignText then byteTy else t
    pure [.int (.ofInt .uint64 (← pointerAddress t v))]
  | _, _, .none => pure []
  | _, _, .bool b => pure [.bool b]
  | n + 1, .struct s, .struct _ fs => do
    if let some t := heldPointer? prog s then
      let some (.list vs _) := fs.lookup heldField | stuck "an optional value with no field"
      return ← if vs.isEmpty then pure [.int (.ofInt .uint64 0)] else foreignNumbers prog n t (vs.elem 0)
    let some sd := prog.structs.find? (·.name == heldStruct s) | stuck s!"unknown struct {s}"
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
function, and what it leaves of them. `fuel` bounds the depth of the fields of
a struct. -/
def foreignResult (prog : Program) : Nat → Ty → ForeignResult → Option (Value × ForeignResult)
  | _, .noneType, rs => some (.none, rs)
  | _, .bool, .int n :: rs => some (.bool (n.toInt % 2 != 0), rs)
  | _, .num (.int j), .int n :: rs =>
    if j.width ≤ n.kind.width then some (integerValue j (ScalarInt.ofInt j n.toInt).toInt, rs) else none
  | _, .num (.float f), .float x :: rs => if x.format == f then some (.ofNumber (.float x), rs) else none
  | _, .listIter _ (.pointer ..), .int n :: rs =>
    if n.kind.width == 64 then some (.pointer (.address (n.toInt % 2 ^ 64).toNat), rs) else none
  | fuel + 1, .struct s, rs => do
    if let some t := heldPointer? prog s then
      let (v, left) ← foreignResult prog fuel t rs
      return (.struct s [(heldField, .packed (if v matches .pointer (.address 0) then [] else [v]))], left)
    let sd ← prog.structs.find? (·.name == heldStruct s)
    let (fs, rs) ← sd.fields.foldlM (init := (([] : List (Name × Value)), rs)) fun (fs, rs) (f, t) => do
      let (v, rs) ← foreignResult prog fuel t rs
      pure (fs ++ [(f, v)], rs)
    pure (.struct s fs, rs)
  | _, _, _ => none

/-- The magnitude of the integer `n` of the kind `k`. The lowest one has none,
and gives itself. -/
def magnitude (k : IntKind) (n : Int) : ForeignResult := given k n.natAbs

/-- The letter `c` of the ASCII letters from `first` on as the one from `to`
on, and any other character as it is. A character from -128 to -2 stands for a byte. -/
def shiftLetter (first to : Int) (c : Int) : EvalM ForeignResult := do
  if c ≤ -2 && c ≥ -128 then return given .int32 (c + 256)
  pure (given .int32 (if first ≤ c && c < first + 26 then c - first + to else c))

/-- Runs a call of the system with the numbers `args` for the registers
`registers`, and gives its result. A call that reads a register which the
program does not set is outside the subset. -/
def runSystemCall (registers : List String) (args : List Number) : EvalM ForeignResult := do
  let set := registers.zip args
  let some n := (set.lookup "rax").bind (foreignInt .int32)
    | throw (.outside "a call of the system whose number is of less than 32 bits")
  let some (ks, call) := systemCall n | throw (.outside s!"the system call {n}")
  let some ns := (systemRegisters.tail.zip ks).mapM fun (r, k) => (set.lookup r).bind (foreignInt k)
    | throw (.outside s!"the system call {n} with fewer arguments, or shorter ones, than the system reads")
  return given .int64 (← call ns)

/-- The C functions that work on memory, by what they take: an address is a
`UInt64`. -/
def foreignTables : List (List (Name × List IntKind) × (Name → List Int → EvalM ForeignResult)) :=
  [(memoryFunctions, runOnMemory), (heapFunctions, runOnHeap), (textFunctions, runOnText),
   (numberFunctions, readNumber), (fileFunctions, runOnFiles), (libraryFunctions, runInLibrary),
   (markInstructions, runOnMarks)]

/-- Runs the C function `f` with the numbers `args`, and gives its results.
Numbers past those that `f` takes are ignored. `fixed` is how many arguments
the call says are not among those of which `f` takes any number. -/
def runForeign (f : Name) (args : List Number) (fixed : Option Nat := none) : EvalM ForeignResult := do
  let take (ks : List IntKind) : EvalM (List Int) := do
    if args.length < ks.length then throw (.outside s!"too few arguments of the C function `{f}`")
    let some ns := (ks.zip args).mapM fun (k, x) => foreignInt k x
      | throw (.outside s!"an argument of the C function `{f}` that is not what C declares")
    pure ns
  if let some registers := callRegisters? f then return ← runSystemCall registers args
  match f with
  | "abs" => return magnitude .int32 ((← take [.int32]).headD 0)
  | "labs" | "llabs" => return magnitude .int64 ((← take [.int64]).headD 0)
  | "toupper" => shiftLetter 97 65 ((← take [.int32]).headD 0)
  | "tolower" => shiftLetter 65 97 ((← take [.int32]).headD 0)
  | "div" =>
    let [a, b] ← take [.int32, .int32] | return []
    if b == 0 || (b == -1 && a == IntKind.int32.bounds.lower) then throw (.outside "a division by 0 or out of range in C")
    return given .int32 (a.tdiv b) ++ given .int32 (a.tmod b)
  | "ldiv" | "lldiv" =>
    let [a, b] ← take [.int64, .int64] | return []
    if b == 0 || (b == -1 && a == IntKind.int64.bounds.lower) then throw (.outside "a division by 0 or out of range in C")
    return given .int64 (a.tdiv b) ++ given .int64 (a.tmod b)
  | "usleep" => do waitFor (((← take [.uint32]).headD 0).toNat * 1000); return given .int32 0
  | "close" => return given .int32 (← settle (← closeDescriptor ((← take [.int32]).headD 0)))
  | "lseek" =>
    let [d, n, how] ← take [.int32, .int64, .int32] | return []
    return given .int64 (← settle (← seekIn d n how))
  | "mmap" =>
    let [at_, n, protection, flags, d, offset] ← take [.int64, .int64, .int32, .int32, .int32, .int64] | return []
    return given .int64 (← settle (← mapMemory at_ n protection flags d offset))
  | "munmap" =>
    let [at_, n] ← take [.int64, .int64] | return []
    return given .int32 (← settle (← unmapMemory at_ n))
  | "madvise" =>
    let [at_, n, what] ← take [.int64, .int64, .int32] | return []
    return given .int32 (← settle (← adviseMemory at_ n what))
  | _ =>
    if let some (test, passed) := characterTest? f then
      let c := (← take [.int32]).headD 0
      if c < -1 || c > 255 then throw (.outside "a character that is no byte, given to a C function")
      return given .int32 (if c ≥ 0 && test c.toNat then passed else 0)
    if let some ks := formatFunctions.lookup f then return ← runFormat f (← take ks) (args.drop ks.length) fixed
    if let some (g, fmt) := floatFunction? f then return ← runOnFloats g fmt args
    let found := foreignTables.findSome? fun (table, run) => (table.lookup f).map (·, run)
    let some (ks, run) := found | throw (.outside s!"the C function `{f}`")
    run f (← take ks)

/-- The levels of structs in structs that a value has which a C function takes
or gives. -/
def foreignDepth : Nat := 100

/-- `pthread_create(tid, attributes, f, x)`, where `f` is the function `fd` of the
program: makes a thread that runs `f(x)`, which takes its first turn at once,
and stores the number of the thread at `tid`. -/
def startThread (prog : Program) (tid : Nat) (fd : FunDecl) (x : Int) :
    EvalM ForeignResult := do
  let outside {α : Type} : EvalM α := throw (.outside s!"a thread that runs `{baseName fd.name}`")
  let ps := fd.params.filter (·.conv != .out)
  if fd.raises || ps.length > 1 then outside
  let old := (← get).store.size
  let args ← ps.mapM fun p => do
    let some (v, _) := foreignResult prog foreignDepth p.ty (given .uint64 x) | outside
    alloc v
  let number ← hide unended
  writeWords tid [number]
  let result := (number - 1).toNat
  modify fun m =>
    let races := m.threads.races.getD (Races.begin old)
    { m with threads := { m.threads with
      others := m.threads.others + 1, made := ⟨races.count, fd, args, result⟩ :: m.threads.made,
      races := some (races.start result) } }
  turn
  pure (given .int32 0)

/-- What the thread `t` does, where `call` calls a function of the program: it
calls its function, and keeps what that gives for `pthread_join`. -/
def runThread (prog : Program) (call : FunDecl → List Arg → EvalM Result) (t : NewThread) : EvalM Result := do
  let .value v ← call t.fd (t.args.map .temp) | throw (.outside s!"a thread that runs `{baseName t.fd.name}`")
  writeRef ⟨t.result, []⟩ (← match ← foreignNumbers prog foreignDepth t.fd.result v with
    | [.int n] => pure (if n.kind.width == 64 then .intLit n.toInt else .none)
    | _ => pure .none)
  pure (.value .none)

/-- The type of the elements in the memory at `address`, if they have `size`
bytes. -/
def elementsAt (address size : Nat) : EvalM (Option Ty) := do
  let some t ← elementAt address | return none
  pure (if (← strideOf t) == size then some t else none)

/-- `qsort(at, count, size, f)`, and `bsearch(key, at, count, size, f)` with a
`key`, where `f` is the function `fd` of the program and `call` calls it. It
takes two addresses and gives an `Int32`. -/
def orderElements (prog : Program) (call : FunDecl → List Arg → EvalM Result) (key : Option Nat)
    (address count size : Nat) (fd : FunDecl) : EvalM ForeignResult := do
  let outside {α : Type} : EvalM α := throw (.outside s!"a comparison by `{baseName fd.name}` in C")
  let [p, q] := fd.params.filter (·.conv != .out) | outside
  if fd.raises || fd.result != .num (.int .int32) then outside
  let compare (a b : Nat) : EvalM Int := do
    let args ← [(p, a), (q, b)].mapM fun (p, x) => do
      let some (v, _) := foreignResult prog foreignDepth p.ty (given .uint64 x) | outside
      pure (.temp (← alloc v))
    let .value v ← call fd args | outside
    let .num (.int n) := v | outside
    let n := n.toInt
    pure n
  if size == 0 then throw (.outside "elements of no size in C")
  match key with
  | some key => return given .uint64 (← searchElements (compare key) size address (count + 1) 0 count)
  | none =>
    if count > 1 then
      let buffer ← newBlock (count * size)
      sortElements compare (copyElements (← elementsAt address size) size) size buffer count address count
      freeBlock buffer
    pure []

/-- Calls the C function `f` with the values `args` of the types `ts`, for a
result of the type `t`, where `call` calls a function of the program, and
`fixed` is as for `runForeign`. No C function runs at compile time. -/
def callForeign (prog : Program) (call : FunDecl → List Arg → EvalM Result) (f : Name) (fixed : Option Nat) (t : Ty)
    (ts : List Ty) (args : List Value) : EvalM Value := do
  if (← get).system.isNone then stuck "a call of a C function at compile time"
  let numbers (ts : List Ty) (vs : List Value) : EvalM (List Number) := do
    pure (← (ts.zip vs).mapM fun (t, v) => foreignNumbers prog foreignDepth t v).flatten
  let outside {α : Type} : EvalM α := throw (.outside s!"such a call of `{f}`")
  -- The function of the program among the arguments, and the other ones, all words.
  let given? := args.findIdx? (· matches .fn _)
  let withFunction : EvalM (FunDecl × List Nat) := do
    let some i := given? | outside
    let some (.fn g) := args[i]? | outside
    let some fd := findCallee prog g | outside
    let some ns := (← numbers (ts.eraseIdx i) (args.eraseIdx i)).mapM (foreignInt .uint64) | outside
    pure (fd, ns.map Int.toNat)
  let rs ← match f, given? with
    | "pthread_create", some 2 => do
      let (fd, [tid, _, x]) ← withFunction | outside
      startThread prog tid fd x
    | "qsort", some 3 => do
      let (fd, [address, count, size]) ← withFunction | outside
      orderElements prog call none address count size fd
    | "bsearch", some 4 => do
      let (fd, [key, address, count, size]) ← withFunction | outside
      orderElements prog call (some key) address count size fd
    | _, _ => runForeign f (← numbers ts args) fixed
  let some (v, _) := foreignResult prog foreignDepth t rs
    | throw (.outside s!"a result of the C function `{f}` that is not what C declares")
  pure v

end MojoGrimoire.Interp
