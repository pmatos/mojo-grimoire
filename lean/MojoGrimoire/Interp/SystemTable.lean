import MojoGrimoire.Interp.SystemCall

/-!
The clocks of the system, a program that starts again, and the table of the calls of the
system by their numbers (#1907).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-! # Clocks -/

/-- The number of the program among those that run. The machine gives it, and
the model has always the same. -/
def processNumber : Int := 1000

/-- The seconds between the start of 1970 and the start of the run on the
model's clock of the date. -/
def startDate : Nat := 1700000000

/-- The clocks that show the date, and those that never go back or show how long the program or
its thread has run. Two others, 8 and 9, need a part that can wake a machine, which this one
does not have. -/
def dateClocks : List Int := [0, 5, 11]

/-- See `dateClocks`. -/
def steadyClocks : List Int := [1, 2, 3, 4, 6, 7]

/-- Whether the clock `k` below 0 is one: that of the program with a number, 0 for the
program itself, or of a thread of this program. The lowest three bits say which. -/
def programClock (k : Int) : EvalM Bool := do
  if k % 4 == 3 then return false
  let number := -(k / 8) - 1
  if number == 0 || (number == processNumber && k % 8 < 4) then return true
  throw (.outside s!"the clock {k} of `clock_gettime`")

/-- `clock_gettime(k, to)`. The clocks that do not show the date all show the same: a program
never waits for another. -/
def readTime (k : Int) (to : Nat) : EvalM Int := do
  unless ← if k < 0 then programClock k else pure ((dateClocks ++ steadyClocks).contains k) do return badArgument
  let .ok now ← askSystem (.done ·.readClock) | return badArgument
  let now := if dateClocks.contains k then now + startDate * 1000000000 else now
  if to < lowestAddress then return badAddress
  writeWords to [now / 1000000000, now % 1000000000]
  pure 0

/-- `getrusage(who, to)` for the program (0) or its thread (1): the time used, the most memory
used in kilobytes, and nothing of the rest. For the other programs that it started (-1),
which are none, all is 0. -/
def readUse (who : Int) (to : Nat) : EvalM Int := do
  if who != 0 && who != 1 && who != -1 then return badArgument
  if to < lowestAddress then return badAddress
  let .ok now ← askSystem (.done ·.readClock) | return badArgument
  let memory := ((← get).book.free - firstAddress) / 1024 + 1
  let used : List Int := [now / 1000000000, now % 1000000000 / 1000, 0, 0, memory]
  writeWords to (if who == -1 then List.replicate 18 0 else used ++ List.replicate 13 0)
  pure 0

/-! # The table -/

/-- The texts whose addresses are in the list at `address`, up to the address 0. There are at most
`fuel`. -/
def textsAt (address : Nat) : Nat → EvalM (List String)
  | 0 => throw (.outside "too many texts for a program that starts")
  | fuel + 1 => do
    let at_ ← readWord address
    if at_ == 0 then return []
    let some text := String.fromUTF8? (← readToZero at_ longestText) | throw (.outside "an argument that is no text")
    pure (text :: (← textsAt (address + 8) fuel))

/-- The path that names the program itself. -/
def ownPath : String := "/proc/self/exe"

/-- Starts the program again with the arguments and the variables at the two addresses, in the
place of this run. The files stay as they are. What C kept is lost, its output too. -/
def startAgain (arguments variables : Nat) : EvalM Int := do
  if arguments == 0 || variables == 0 then throw (.outside "a program that starts with no list of its arguments")
  let arguments ← textsAt arguments 65536
  let environment := (← textsAt variables 65536).map fun text =>
    match text.splitOn "=" with
    | x :: v => (x, "=".intercalate v)
    | [] => ("", "")
  if arguments.isEmpty then throw (.outside "a program that starts with no name")
  let files := ((← get).system.map (·.opened)).getD []
  if files.any (!·.2.target matches .input | .output _) || (← get).threads.others > 0 then
    throw (.outside "open files and threads of a program that starts again")
  modify fun m => { m with system := m.system.map fun s => { s with
    arguments, environment, libraryPath := (environment.lookup "LD_LIBRARY_PATH").getD "", foreign := {}, random := {} } }
  throw .restarted

/-- `execve(path, arguments, variables)`. No file of the model is a program, but for the
program itself. -/
def executePath (path arguments variables : Nat) : EvalM Int := do
  if path < lowestAddress then return badAddress
  let some path := String.fromUTF8? (← readToZero path longestText) | throw (.outside "a path that is no text")
  if path == ownPath then return ← startAgain arguments variables
  let there ← askSystem fun s => match s.resolve path with
    | .done p => if s.entry p == .missing then .failed .noSuchFile else .done ((), s)
    | .failed e => .failed e
    | .outside what => .outside what
  pure (failing (match there with | .ok _ => 13 | .error e => e.number))

/-- Whether the system has no call with the number `n`, now or soon. -/
def noSystemCall (n : Int) : Bool := n < 0 || n ≥ 500

/-- What the call of the system with the number `n` reads from the registers
for arguments, and what it does, if the model has it. An `openat` that makes a file reads
one register more, its rights. The model's machine counts no events, which 298 asks for. -/
def systemCall (n : Int) : Option (List IntKind × (List Int → EvalM Int)) :=
  let address (n : Int) : Nat := (n % 2 ^ 64).toNat
  let entry (ks : List IntKind) (run : List Int → Option (EvalM Int)) : Option (List IntKind × (List Int → EvalM Int)) :=
    some (ks, fun ns => (run ns).getD (stuck "a call of the system with too few arguments"))
  match n with
  | 0 => entry [.int32, .uint64, .int64] fun | [d, to, n] => readDescriptor d (address to) n | _ => none
  | 1 => entry [.int32, .uint64, .int64] fun | [d, from_, n] => writeDescriptor d (address from_) n | _ => none
  | 3 => entry [.int32] fun | [d] => closeDescriptor d | _ => none
  | 8 => entry [.int32, .int64, .int32] fun | [d, n, how] => seekIn d n how | _ => none
  | 9 => entry [.int64, .int64, .int32, .int32, .int32, .int64] fun
    | [at_, n, protection, flags, d, offset] => mapMemory at_ n protection flags d offset
    | _ => none
  | 11 => entry [.int64, .int64] fun | [at_, n] => unmapMemory at_ n | _ => none
  | 28 => entry [.int64, .int64, .int32] fun | [at_, n, what] => adviseMemory at_ n what | _ => none
  | 39 => entry [] fun _ => some (pure processNumber)
  | 59 => entry [.uint64, .uint64, .uint64] fun
    | [path, arguments, variables] => executePath (address path) (address arguments) (address variables)
    | _ => none
  | 98 => entry [.int32, .uint64] fun | [who, to] => readUse who (address to) | _ => none
  | 228 => entry [.int32, .uint64] fun | [k, to] => readTime k (address to) | _ => none
  | 257 => entry [.int32, .uint64, .int32] fun
    | directory :: path :: flags :: rights => openAt directory (address path) flags rights.head?
    | _ => none
  | 298 => entry [] fun _ => some (pure (failing 38))
  | n => if noSystemCall n then entry [] fun _ => some (pure (failing 38)) else none

end MojoGrimoire.Interp
