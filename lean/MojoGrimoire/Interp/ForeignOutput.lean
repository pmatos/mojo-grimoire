import MojoGrimoire.Core.ForeignFormat
import MojoGrimoire.Interp.ForeignResult

/-!
C functions that write a text by a format, and the output of C (#2086).

The output of C has a buffer of its own: what `puts` and `printf` write comes
out when the buffer is full, when the program flushes it and when it ends. What
`write` and `print` write comes out at once.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-! # The output of C -/

/-- Writes `bytes` to the standard output at once. -/
def emitBytes (bytes : ByteArray) : EvalM Unit := do
  if bytes.size != 0 then emit (← programText bytes.toList "a text on standard output")

/-- Writes what the buffer of the output holds. -/
def flushOutput : EvalM Unit := do
  let bytes := (← foreignState).output
  changeForeign fun s => { s with output := .empty }
  emitBytes bytes

/-- Adds `bytes` to the output of C. A buffer that they fill is written, with
the whole buffers that follow. -/
def bufferOutput (bytes : List UInt8) : EvalM Unit := do
  let all := (← foreignState).output ++ ⟨bytes.toArray⟩
  if all.size ≤ outputKept then changeForeign fun s => { s with output := all }
  else
    let written := all.size / outputKept * outputKept
    emitBytes (all.extract 0 written)
    changeForeign fun s => { s with output := all.extract written all.size }

/-! # Formats -/

/-- What `printf` writes for the format `format` and the arguments `args`.
`floats` holds when the call says that a `Float64` may be among them. -/
def formatted (format : List UInt8) (args : List Number) (floats : Bool) : EvalM (List UInt8) := do
  let some pieces := directivePieces format.length format | throw (.outside "a format of C that ends in a directive")
  let mut left := args
  let mut written : List (List UInt8) := []
  for piece in pieces do
    match piece with
    | .text bytes => written := bytes :: written
    | .directive d =>
      let (width, rest) ← count (some d.width) left
      let (precision, rest) ← count d.precision rest
      let width := width.getD 0
      let d := if width < 0 then { d with left := true } else d
      let precision := precision.bind fun n => if n < 0 then none else some n.toNat
      let x :: rest := rest | throw (.outside "too few arguments for a format of C")
      written := (← directive d width.natAbs precision x) :: written
      left := rest
  pure written.reverse.flatten
where
  /-- A width or a precision, which may be an argument, and the arguments that
  are left. -/
  count (c : Option FormatCount) (args : List Number) : EvalM (Option Int × List Number) :=
    match c, args with
    | none, _ => pure (none, args)
    | some (.given n), _ => pure (some n, args)
    | some .argument, .int n :: rest => pure (some (ScalarInt.ofInt .int32 n.toInt).toInt, rest)
    | some .argument, _ => throw (.outside "a width in a format of C that is no integer")
  /-- What the directive `d` writes for `x`. -/
  directive (d : Directive) (width : Nat) (precision : Option Nat) (x : Number) : EvalM (List UInt8) := do
    let isOne (letters : String) : Bool := (asciiBytes letters).contains d.letter
    match x with
    | .int n =>
      if isOne "diouxX" then
        if n.kind.width < min 32 d.bits || (d.bits == 64 && n.kind.width < 64) then
          throw (.outside "an argument of a format of C that is too small")
        pure (d.whole width precision n.toInt)
      else if isOne "c" then pure (d.bytes width [UInt8.ofNat (n.toInt % 256).toNat])
      else if isOne "s" && n.kind.width == 64 then
        let address := (n.toInt % 2 ^ 64).toNat
        let text ← if address == 0 then pure (asciiBytes "(null)") else match precision with
          | none => textAt address
          | some p => textUpTo address p
        pure (d.bytes width text)
      else throw (.outside "a directive of a format of C that does not fit its argument")
    | .float x =>
      if !isOne "fFeEgG" || x.format != .float64 then
        throw (.outside "a directive of a format of C that does not fit its argument")
      if !floats then throw (.outside "a `Float64` for a C function with no `num_fixed_args`")
      pure (d.float width precision x)
    | _ => throw (.outside "an argument of a format of C that is no number")

/-! # Reading by a format -/

/-- `sscanf(text, format, …)`: the numbers and words of `text` that `format`
names go to the addresses `places`. Gives how many it stored, and -1 when the
text ends before the first. -/
def scanText (text format : List UInt8) (places : List Nat) : EvalM Int := do
  let some pieces := directivePieces format.length format | throw (.outside "a format of C that ends in a directive")
  let mut rest := text
  let mut left := places
  let mut stored := 0
  for piece in pieces do
    match piece with
    | .text bytes =>
      for b in bytes do
        if isBlank b then rest := rest.dropWhile isBlank
        else if rest.head? == some b then rest := rest.tail
        else return if rest.isEmpty && stored == 0 then -1 else stored
    | .directive d =>
      let .given 0 := d.width | throw (.outside "a width in a format of `sscanf`")
      let letter := d.letter
      if letter != 99 then rest := rest.dropWhile isBlank
      if rest.isEmpty then return if stored == 0 then -1 else stored
      let to :: more := left | throw (.outside "too few arguments for a format of C")
      let number (bytes : Nat) (n : Int) : EvalM Unit := do
        writeMemory to ⟨((lowDigits 256 bytes (n % 2 ^ (8 * bytes)).toNat).map UInt8.ofNat).toArray⟩
      let read ← if letter == 100 || letter == 117 then do
          let r := readSigned rest 10
          number (d.bits / 8) r.value
          pure (r.stop.getD 0)
        else if letter == 102 || letter == 101 || letter == 103 then do
          let f : FloatFormat := if d.bits == 64 then .float64 else .float32
          let r := readFloat f rest
          number (if d.bits == 64 then 8 else 4) r.value.bits.toNat
          pure (r.stop.getD 0)
        else if letter == 115 then do
          let word := rest.takeWhile (!isBlank ·)
          putText to word
          pure word.length
        else if letter == 99 then do
          number 1 (rest.headD 0).toNat
          pure 1
        else throw (.outside "a directive of `sscanf`")
      if read == 0 then return stored
      rest := rest.drop read
      left := more
      stored := stored + 1
  pure stored

/-! # The functions -/

/-- What the functions that write by a format take before the numbers for it,
the last of which is the format. -/
def formatFunctions : List (Name × List IntKind) :=
  [("printf", [.uint64]), ("sprintf", [.uint64, .uint64]), ("snprintf", [.uint64, .uint64, .uint64]),
   ("dprintf", [.int32, .uint64]), ("sscanf", [.uint64, .uint64])]

/-- Writes `bytes` to the descriptor `d`: the number of bytes, or -1. -/
def writeDescriptor (d : Int) (bytes : ByteArray) : EvalM Int := do
  if d < 0 then return ← settle (failing FileError.badDescriptor.number)
  if d == 1 then
    emitBytes bytes
    return bytes.size
  if d == 2 then
    let text ← programText bytes.toList "a text on standard error"
    modify fun m => { m with system := m.system.map fun s => { s with errorOutput := s.errorOutput.push text } }
    return bytes.size
  match ← onSystem (fun s => match s.write d.toNat bytes with
      | .done s => .done ((), s)
      | .failed e => .failed e
      | .outside what => .outside what) with
  | .ok _ => pure bytes.size
  | .error _ => pure (-1)

/-- Runs the function `f` of `formatFunctions` on `args`, whose numbers for the
format are `rest`. The call says that `fixed` arguments come before those. -/
def runFormat (f : Name) (args : List Int) (rest : List Number) (fixed : Option Nat) : EvalM ForeignResult := do
  let format ← textAt (args.getLastD 0).toNat
  let first := (args.headD 0).toNat
  if f == "sscanf" then
    let places ← rest.mapM fun
      | .int n => pure (n.toInt % 2 ^ 64).toNat
      | _ => throw (.outside "a place for `sscanf` that is no address")
    return given .int32 (← scanText (← textAt first) format places)
  let text ← formatted format rest (fixed == some args.length)
  match f with
  | "printf" => bufferOutput text
  | "sprintf" => putText first text
  | "snprintf" =>
    let n := (args.getD 1 0).toNat
    if n != 0 then putText first (text.take (n - 1))
  | _ => return given .int32 (← writeDescriptor (args.headD 0) ⟨text.toArray⟩)
  pure (given .int32 text.length)

end MojoGrimoire.Interp
