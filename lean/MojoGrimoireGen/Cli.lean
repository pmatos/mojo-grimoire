import MojoGrimoireGen.Scalar
import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.Reject
import MojoGrimoireGen.Variants
import MojoGrimoireGen.Shrink
import MojoGrimoireGen.Statements.Errors
import MojoGrimoireGen.Statements.Runs
import MojoGrimoire.Driver.Main

/-!
The commands of the generator, which write generated programs to the disk
for the compiler to run (#500, #292). The executable `mojo-grimoire` runs
them when its first argument names one (`MojoGrimoireCli`):

- `mojo-grimoire generate [--fragment F] [--verbose] --seed S --count N
  --out DIR` writes the programs of the seeds `S` to `S + N - 1` of the
  fragment `F`, `full` (the default) or `scalar`, as `DIR/F_SEED.mojo`,
  each with the outcome that the model predicts beside it,
  `DIR/F_SEED.json`, in the format that `scripts/conformance.py` records.
  With `--verbose`, each program prints every value it folds into its
  checksum (`MojoGrimoireGen.Checksum`). With `--rejected`, it writes
  instead, for each seed, each mutation of its program that validation
  rejects (`MojoGrimoireGen.Reject`), as `DIR/CLASS_SEED.mojo`, named by
  the class of the rejection, with its outcome. With `--variants`, it
  writes beside each program the variants that the model shows equivalent
  to it (`MojoGrimoireGen.Variants`), as `DIR/F_SEED_KIND_I.mojo`. A seed whose program
  is not defined (`defined`) is skipped and named on standard error: the
  generator should never make one.
- `mojo-grimoire shrink FILE --out DIR` writes each defined program one
  step smaller than the one of `FILE` (`definedShrinks`), as
  `DIR/NNNN.mojo` with its outcome, in the order of the steps, so that a
  caller can keep the first that still disagrees with the compiler.
- `mojo-grimoire statements --kind K --seed S --count N` prints the
  statements of the seeds `S` to `S + N - 1` for the setup `K`, `errors` or
  `runs` (`MojoGrimoireGen.Statements`), each a JSON string on a line.

It exits with 0, with 1 when a program was skipped, and with 4 when the
command line or a file could not be used.
-/

namespace MojoGrimoireGen.Cli

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Driver

/-- `s` as a JSON string. -/
def jsonString (s : String) : String :=
  let esc := s.foldl (init := "") fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else if c.toNat < 0x20 then
      let hex := Nat.toDigits 16 c.toNat
      acc ++ "\\u" ++ String.ofList (List.replicate (4 - hex.length) '0' ++ hex)
    else acc.push c
  "\"" ++ esc ++ "\""

/-- Serialize the outcome, printed lines, error class and diagnostic.
Suite programs use the format of `scripts/conformance.py`. The model's
`outside` result is for inspection only. The generator and shrinker
filter it out with `defined` and rejected cases require a rejection. -/
def outcomeJson (o : Outcome) : String :=
  let (outcome, out, cls, diag) : String × List String × String × String := match o with
    | .finished out => ("finished", out, "null", "null")
    | .failed e out => ("failed", out, "null", jsonString (RunError.name e))
    | .outside what out => ("outside", out, "null", jsonString what)
    | .rejected r => ("rejected", [], jsonString (CheckError.className r.error),
        jsonString s!"in {r.decl}")
  let stdout := if out.isEmpty then "[]" else
    "[\n" ++ ",\n".intercalate (out.map ("    " ++ jsonString ·)) ++ "\n  ]"
  "{\n  \"outcome\": " ++ jsonString outcome ++ ",\n  \"stdout\": " ++ stdout ++
    ",\n  \"class\": " ++ cls ++ ",\n  \"diagnostic\": " ++ diag ++ "\n}\n"

/-- Writes the program `prog` as `dir/name.mojo`, with the outcome `o` as
`dir/name.json`. -/
def writeProgram (dir : System.FilePath) (name : String) (prog : Program) (o : Outcome) : IO Unit := do
  IO.FS.writeFile (dir / s!"{name}.mojo") prog.print
  IO.FS.writeFile (dir / s!"{name}.json") (outcomeJson o)

/-- The fragments that the generator writes programs of: the scalar
fragment (`Scalar.genProgram`) or the whole subset (`Full.genProgram`). -/
inductive Fragment where
  | scalar
  | full
  deriving DecidableEq, Repr

/-- The fragment that a name on the command line gives. -/
def Fragment.ofName? : String → Option Fragment
  | "scalar" => some .scalar
  | "full" => some .full
  | _ => none

/-- The fragment's name, which starts the names of its files. -/
def Fragment.name : Fragment → String
  | .scalar => "scalar"
  | .full => "full"

/-- The generator of the fragment, verbose or not. -/
def Fragment.gen (verbose : Bool) : Fragment → G Program
  | .scalar => Scalar.genProgram { verbose }
  | .full => Full.genProgram { verbose }

/-- What the command line asks for. -/
inductive Command where
  | generate (fragment : Fragment) (verbose rejected variants : Bool) (seed count : Nat)
      (out : String)
  | shrink (file out : String)
  | statements (grammar : Statements.Grammar) (seed count : Nat)

/-- The command `generate` with the options that `args` give, after those
given so far: whether the programs print their checksum's values, are
rejected mutations, and come with their variants. -/
def parseGenerate (fragment : Fragment) (verbose rejected variants : Bool) :
    List String → Option Command
  | "--fragment" :: f :: rest => do
    parseGenerate (← Fragment.ofName? f) verbose rejected variants rest
  | "--verbose" :: rest => parseGenerate fragment true rejected variants rest
  | "--rejected" :: rest => parseGenerate fragment verbose true variants rest
  | "--variants" :: rest => parseGenerate fragment verbose rejected true rest
  | ["--seed", s, "--count", n, "--out", out] => do
    pure (.generate fragment verbose rejected variants (← s.toNat?) (← n.toNat?) out)
  | _ => none

/-- The command that the arguments give. -/
def parseArgs : List String → Option Command
  | "generate" :: rest => parseGenerate .full false false false rest
  | ["shrink", file, "--out", out] => some (.shrink file out)
  | ["statements", "--kind", kind, "--seed", s, "--count", n] => do
    let grammar ← [("errors", Statements.errors), ("runs", Statements.runs)].lookup kind
    pure (.statements grammar (← s.toNat?) (← n.toNat?))
  | _ => none

/-- The usage line. -/
def usage : String :=
  "usage: mojo-grimoire generate [--fragment full|scalar] [--verbose] [--rejected] " ++
    "[--variants] --seed S --count N " ++
    "--out DIR | " ++
    "mojo-grimoire shrink FILE --out DIR | " ++
    "mojo-grimoire statements --kind errors|runs --seed S --count N"

/-- `n` written with at least four digits. -/
def fourDigits (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (4 - s.length) '0') ++ s

/-- Runs the command on the arguments `args`, and gives the exit code. -/
def main (args : List String) : IO UInt32 := do
  let some cmd := parseArgs args | IO.eprintln usage; pure 4
  match cmd with
  | .generate fragment verbose rejected variants seed count out =>
    IO.FS.createDirAll out
    let mut skipped := 0
    for i in List.range count do
      let s := seed + i
      match (runG (fragment.gen verbose) s).bind fun p => (defined p).map (p, ·) with
      | none =>
        IO.eprintln s!"seed {s}: the generator made no defined program"
        skipped := skipped + 1
      | some (p, o) =>
        if !rejected then
          writeProgram out s!"{fragment.name}_{s}" p o
          if variants then
            for ((kind, v), i) in (Variants.variants p).zip (List.range 100) do
              writeProgram out s!"{fragment.name}_{s}_{kind}_{i}" v o
        else
          for (cls, mutate) in Reject.mutations do
            let q := mutate p
            let o := match withCases q with
              | .ok q => run (inferRaw q) genFuel
              | .error r => .rejected r
            match o with
            | o@(.rejected r) =>
              if CheckError.className r.error == cls && q.roundTrips then
                writeProgram out s!"{cls}_{s}" q o
              else
                IO.eprintln s!"seed {s}: the mutation for {cls} is not rejected with it"
                skipped := skipped + 1
            | _ =>
              IO.eprintln s!"seed {s}: the mutation for {cls} is accepted"
              skipped := skipped + 1
    pure (if skipped == 0 then 0 else 1)
  | .statements grammar seed count =>
    for i in List.range count do
      if let some s := runG (Statements.statement grammar) (seed + i) then
        IO.println (jsonString s)
    pure 0
  | .shrink file out =>
    let source ← try IO.FS.readFile file catch e => do
      IO.eprintln s!"cannot read {file}: {e}"
      return 4
    match parseRaw source with
    | .error e =>
      IO.eprintln s!"syntax error: line {e.line}: {e.message}"
      pure 4
    | .ok prog =>
      IO.FS.createDirAll out
      let smaller := definedShrinks prog
      for ((p, o), i) in smaller.zip (List.range smaller.length) do
        writeProgram out (fourDigits i) p o
      pure 0

end MojoGrimoireGen.Cli
