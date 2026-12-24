import MojoGrimoire.Interp.Operand
import MojoGrimoire.Interp.ForeignFiles
import MojoGrimoire.Interp.ForeignMath
import MojoGrimoire.Interp.ForeignSort
import MojoGrimoire.Core.Foreign

/-!
Calls of C functions (#1907, #2086), and what those do that take and give
numbers or ask the system for memory. The other modules with `Foreign` in
their name have those on memory, texts, files and floating-point numbers. A
function that is in none of them is outside the subset.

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
    let sd ← prog.structs.find? (·.name == s)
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

/-- An operation of C on the open file `d`, which gives an integer of the kind
`k`, -1 when it fails. The model does not say what a program does with its
standard output and error. -/
def onDescriptor (k : IntKind) (d : Int) (act : Nat → System → Answer (Int × System)) :
    EvalM ForeignResult := do
  if d == 1 || d == 2 then throw (.outside "a C function on standard output or error")
  if d < 0 then return given k (← failing .badDescriptor)
  match ← onSystem (act d.toNat) with
  | .ok n => pure (given k n)
  | .error _ => pure (given k (-1))

/-- Whether all bits of `n` are among those of `among`. -/
def onlyFlags (n among : Nat) : Bool := n &&& among == n

/-- `mmap(at, n, protection, flags, d, offset)`: new memory, in pages, and
where it starts, or -1. The memory is of zero bytes with the flag 0x20, and
else of the bytes of the open file `d`. What depends on the machine, how much
memory there is, is outside the subset. -/
def mapMemory (at_ n protection flags d offset : Int) : EvalM Int := do
  if n ≤ 0 || n ≥ 2 ^ 47 || offset % pageSize != 0 then return -1
  let kind := flags % 4
  if kind == 0 then return -1
  if at_ != 0 || kind == 3 || !onlyFlags flags.toNat 0x2C023 then throw (.outside "a call of `mmap` of this form")
  if flags.toNat &&& 0x20 != 0 then
    if protection != 3 then throw (.outside "memory that a program may not both read and write")
    if n > 2 ^ 32 && flags.toNat &&& 0x4000 == 0 || n > 2 ^ 44 then throw (.outside s!"{n} bytes of memory")
    return ← reserve (pageEnd n.toNat)
  if d < 0 then return -1
  let found ← onSystem fun s => match s.opened.lookup d.toNat with
    | none => .failed .badDescriptor
    | some f => .done ((f, s.contents f.target), s)
  let .ok (f, bytes) := found | return -1
  let bytes := bytes.extract offset.toNat bytes.size
  if protection != 1 || !(f.target matches .file _) || pageEnd n.toNat > pageEnd bytes.size then
    throw (.outside "a file mapped to memory in this form")
  reserve (pageEnd n.toNat) (some (bytes.extract 0 (pageEnd n.toNat)))

/-- `munmap(at, n)`: gives back the pages with the `n` bytes from `at_`. -/
def unmapMemory (at_ n : Int) : EvalM Int := do
  if at_ < 0 || at_ % pageSize != 0 || n ≤ 0 || n > 2 ^ 47 then return -1
  release at_.toNat (pageEnd (at_ + n).toNat)
  pure 0

/-- `madvise(at, n, what)`: only the advice 4, that the pages with the `n`
bytes from `at_` are not needed, changes something: those that are in use, also
when others are not, which gives -1. -/
def adviseMemory (at_ n what : Int) : EvalM Int := do
  if (8 ≤ what && what ≤ 13) || (16 ≤ what && what ≤ 25) || what == 100 || what == 101 then
    throw (.outside s!"the advice {what} of `madvise`")
  if what < 0 || (4 < what && what < 14) || 15 < what || at_ < 0 || at_ % pageSize != 0 || n < 0 then return -1
  if n == 0 then return 0
  let (low, high) := (at_.toNat, pageEnd (at_ + n).toNat)
  let all ← isReserved low high
  if what == 4 then clear low high
  pure (if all then 0 else -1)

/-- The C functions that work on memory, by what they take: an address is a
`UInt64`. -/
def foreignTables : List (List (Name × List IntKind) × (Name → List Int → EvalM ForeignResult)) :=
  [(memoryFunctions, runOnMemory), (heapFunctions, runOnHeap), (textFunctions, runOnText),
   (numberFunctions, readNumber), (fileFunctions, runOnFiles), (libraryFunctions, runInLibrary)]

/-- Runs the C function `f` with the numbers `args`, and gives its results.
Numbers past those that `f` takes are ignored. `fixed` is how many arguments
the call says are not among those of which `f` takes any number. -/
def runForeign (f : Name) (args : List Number) (fixed : Option Nat := none) : EvalM ForeignResult := do
  let take (ks : List IntKind) : EvalM (List Int) := do
    if args.length < ks.length then throw (.outside s!"too few arguments of the C function `{f}`")
    let some ns := (ks.zip args).mapM fun (k, x) => foreignInt k x
      | throw (.outside s!"an argument of the C function `{f}` that is not what C declares")
    pure ns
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
  | "usleep" => do discard (take [.uint32]); return given .int32 0
  | "close" =>
    onDescriptor .int32 ((← take [.int32]).headD 0) fun d s => match s.closeFile d with
      | .done s => .done (0, s)
      | .failed e => .failed e
      | .outside what => .outside what
  | "lseek" =>
    let [d, n, how] ← take [.int32, .int64, .int32] | return []
    let whence? : Option Whence := match how with
      | 0 => some .start
      | 1 => some .here
      | 2 => some .fromEnd
      | _ => none
    let some whence := whence? | return given .int64 (-1)
    onDescriptor .int64 d fun d s => match s.seek d n whence with
      | .done (k, s) => .done (k, s)
      | .failed e => .failed e
      | .outside what => .outside what
  | "mmap" =>
    let [at_, n, protection, flags, d, offset] ← take [.int64, .int64, .int32, .int32, .int32, .int64] | return []
    return given .int64 (← mapMemory at_ n protection flags d offset)
  | "munmap" =>
    let [at_, n] ← take [.int64, .int64] | return []
    return given .int32 (← unmapMemory at_ n)
  | "madvise" =>
    let [at_, n, what] ← take [.int64, .int64, .int32] | return []
    return given .int32 (← adviseMemory at_ n what)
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
program and `call` calls it: runs `f(x)` to its end, keeps what it gives for
`pthread_join`, and stores the number of the thread at `tid`. -/
def startThread (prog : Program) (call : FunDecl → List Arg → EvalM Result) (tid : Nat) (fd : FunDecl) (x : Int) :
    EvalM ForeignResult := do
  let outside {α : Type} : EvalM α := throw (.outside s!"a thread that runs `{baseName fd.name}`")
  let ps := fd.params.filter (·.conv != .out)
  if fd.raises || ps.length > 1 then outside
  let args ← ps.mapM fun p => do
    let some (v, _) := foreignResult prog foreignDepth p.ty (given .uint64 x) | outside
    pure (.temp (← alloc v))
  let kept ← hide .none
  writeWords tid [kept]
  let .value v ← call fd args | outside
  let v ← match ← foreignNumbers prog foreignDepth fd.result v with
    | [.int n] => pure (if n.kind.width == 64 then .intLit n.toInt else .none)
    | _ => pure .none
  if let some r ← hidden? kept then writeRef r v
  pure (given .int32 0)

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
`fixed` is as for `runForeign`. -/
def callForeign (prog : Program) (call : FunDecl → List Arg → EvalM Result) (f : Name) (fixed : Option Nat) (t : Ty)
    (ts : List Ty) (args : List Value) : EvalM Value := do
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
      startThread prog call tid fd x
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
