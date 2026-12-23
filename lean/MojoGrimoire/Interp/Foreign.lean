import MojoGrimoire.Interp.Machine
import MojoGrimoire.Core.Foreign

/-!
What the C functions do that a program may call (#1907), on numbers. A
function that is not here is outside the subset, and so is one that takes or
gives an address.

C takes the low bits of a number that is wider than what the function
declares, and a program takes the low bits of a wider result. The other way
round the upper bits are not defined, so such a call is outside the subset
(`tests/sweep/c-calls/README.md`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The numbers that the value `v` passes to a C function, where `fuel` bounds
the depth of its parts: those of its fields for a struct, those of its elements
for an array, and nothing for `None`. An address is none of them. -/
def foreignNumbers : Nat → Value → Option (List Number)
  | _, .none => some []
  | _, .bool b => some [.bool b]
  | n + 1, .struct _ fs => ((fs.map (·.2)).mapM (foreignNumbers n)).map (·.flatten)
  | n + 1, .list vs _ => (vs.toList.mapM (foreignNumbers n)).map (·.flatten)
  | _, v => v.number?.map ([·])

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
def shiftLetter (first to : Int) (c : Int) : EvalM (List (IntKind × Int)) := do
  if c < -1 || c > 255 then throw (.outside "a character that is no byte, given to a C function")
  pure [(.int32, if first ≤ c && c < first + 26 then c - first + to else c)]

/-- An operation of C on the open file `d`, which gives an integer of the kind
`k`, -1 when it fails. The model does not say what a program does with its
standard output and error. -/
def onDescriptor (k : IntKind) (d : Int) (act : Nat → System → Answer (Int × System)) :
    EvalM (List (IntKind × Int)) := do
  if d == 1 || d == 2 then throw (.outside "a C function on standard output or error")
  if d < 0 then return [(k, -1)]
  match ← onSystem (act d.toNat) with
  | .ok n => pure [(k, n)]
  | .error _ => pure [(k, -1)]

/-- Runs the C function `f` with the numbers `args`, and gives its results.
Numbers past those that `f` takes are ignored. -/
def runForeign (f : Name) (args : List Number) : EvalM (List (IntKind × Int)) := do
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
  | "ldiv" | "lldiv" =>
    let [a, b] ← take [.int64, .int64] | return []
    if b == 0 || (b == -1 && a == IntKind.int64.bounds.lower) then throw (.outside "a division by 0 or out of range in C")
    return [(.int64, a.tdiv b), (.int64, a.tmod b)]
  | "srand" => do discard (take [.uint32]); return []
  | "usleep" => do discard (take [.uint32]); return [(.int32, 0)]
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
    let some whence := whence? | return [(.int64, -1)]
    onDescriptor .int64 d fun d s => match s.seek d n whence with
      | .done (k, s) => .done (k, s)
      | .failed e => .failed e
      | .outside what => .outside what
  | _ => throw (.outside s!"the C function `{f}`")

/-- The levels of structs in structs that a value has which a C function takes
or gives. -/
def foreignDepth : Nat := 100

/-- Calls the C function `f` with the values `args`, for a result of the type
`t`. No C function runs at compile time. -/
def callForeign (prog : Program) (f : Name) (t : Ty) (args : List Value) : EvalM Value := do
  if (← get).system.isNone then stuck "a call of a C function at compile time"
  let some ns := args.mapM (foreignNumbers foreignDepth)
    | throw (.outside s!"an address passed to the C function `{f}`")
  let rs ← runForeign f ns.flatten
  let some (v, _) := foreignResult prog foreignDepth t rs
    | throw (.outside s!"a result of the C function `{f}` that is not what C declares")
  pure v

end MojoGrimoire.Interp
