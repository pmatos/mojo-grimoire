import Lean.Elab.Command
import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.Shrink
import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Elab.Elaborate
import MojoGrimoireTest.Gen.Recheck

/-!
The property tests of the model on generated programs of the whole subset
(#501), over fixed seeds, as for the scalar fragment
(`MojoGrimoireTest.Gen.Scalar`). For each generated program:

- the parser reads its printed text back as the same program;
- it is accepted, `checkProgram`: a rejection is a bug in the generator or
  in validation;
- it is still accepted after elaboration: `checkElaborated` accepts what
  `checkSource` returns, the tested property of #38 (ADR-2026-12-07-0953);
- its run never gets stuck, and it finishes, or fails with an index out
  of bounds or an error that leaves `main`, within the generator's fuel:
  it is `defined`;
- a run that finishes ends by printing `main`'s checksum (#502).

The programs together use every construct the generator writes: a test
that some fraction of them does keeps the generator from quietly losing
one. Shrinking one keeps it defined and makes it smaller.
-/

namespace MojoGrimoireTest.Gen.Full

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Elab
  MojoGrimoire.Interp MojoGrimoireGen

/-- The seeds that every build checks. -/
def seeds : List Nat := List.range 200

/-- The properties that the program generated from `seed` breaks. -/
def problems (seed : Nat) : List String :=
  match runG Full.genProgram seed with
  | none => ["the generator failed"]
  | some raw =>
    let prog := typed raw
    let checks : List (Bool × String) := [
      (raw.roundTrips, "the printer's round trip fails"),
      ((checkProgram prog).isOk, "it is rejected"),
      (rechecks prog, "it is accepted, but rejected after elaboration"),
      (match run prog genFuel with
        | .failed (.stuck _) _ => false
        | _ => true, "its run gets stuck"),
      ((defined raw).isSome, "it is not defined"),
      (match run prog genFuel with
        | .finished out => (out.getLast?.getD "").startsWith "main "
        | _ => true, "it does not end by printing its checksum")]
    checks.filterMap fun (ok, why) => if ok then none else some why

open Lean Elab Command in
#eval show CommandElabM Unit from do
  -- The seeds are checked side by side, since this is one of the longest tests.
  let checks := seeds.map fun seed => Task.spawn fun _ => (seed, problems seed)
  let failures := (checks.map Task.get).filterMap fun (seed, broken) =>
    match broken with
    | [] => none
    | ps =>
      let text := ((runG Full.genProgram seed).map (·.print)).getD ""
      some s!"seed {seed}: {", ".intercalate ps}\n{text}"
  unless failures.isEmpty do
    throwError m!"{failures.length} generated programs break a property:\n" ++
      "\n".intercalate failures

/-- The constructs that the generated programs should use, each with a
piece of text that shows it. -/
def constructs : List (String × String) := [
  ("a struct", "struct "), ("a destructor", "__deinit__"), ("an initializer", "__init__"),
  ("a setter call", ".add_f"), ("a getter call", ".get_f"), ("a list", "List[Int]"), ("an append", ".append("),
  ("a transfer", "^"), ("a reference binding", "ref r"), ("a reference result", "-> ref"),
  ("an 8-bit integer", "Int8("), ("an unsigned integer", "UInt"), ("a float", "Float64("),
  ("a single-precision float", "Float32("), ("a bitwise operation", " & "), ("a shift", " << "),
  ("a power", " ** "), ("a list of another number type", "List[U"),
  ("a tuple", "Tuple["), ("a tuple as a result", "-> Tuple["),
  ("a raise", "raise Error("), ("a raising function", ") raises"), ("a handler", "except"),
  ("a named error", "except e"), ("a finally", "finally:"),
  ("a raising method call", ".try_"), ("a trait", "trait K0"), ("an inherited trait", "(K0):"),
  ("a static method", "@staticmethod"), ("a call of a trait's method", ".ask"),
  ("a generic function", "[T: "), ("two type parameters", ", U: "), ("a written struct", "Writable"),
  ("a loop", "while "), ("a loop over a range", " in range("), ("a loop over a list", " in xs"),
  ("a loop over a literal", " in ["), ("a loop that owns its variable", "for var "),
  ("a loop over references", "for ref "), ("a break", "break\n"), ("a continue", "continue\n"),
  ("a list of structs", "List[S"), ("a list of tuples", "List[Tuple["),
  ("a string", ": String = "), ("a string made of a value", "String("), ("an upper or lower case", "er()"),
  ("a replaced text", ".replace("), ("a padded text", ".ascii_"), ("a joined text", ".join("),
  ("a formatted text", ".format("), ("a test of a text's end", "with("), ("a count in a text", ".count("),
  ("a string changed in place", " += "), ("a list of strings", "List[String]"),
  ("an optional value", "Optional["), ("an optional field", ": Optional["),
  ("an empty optional", "None"), ("the value of an optional", ".value()"),
  ("a taken value", ".take()"), ("a value or another", ".or_else("),
  ("an optional struct", "Optional[S"),
  ("a conditional expression", " else "), ("a call", "f0("), ("a deferred initialization", "var u"),
  ("an argument by keyword", "h=h"), ("a field by keyword", "f0="), ("a separator", "sep="), ("an end", "end="),
  ("parameters that no call names", ", /"), ("parameters that every call names", "*, "),
  ("a slice", ":]"), ("a view with its type", ": Span["), ("a view that changes its list", "Span[mut=True"),
  ("elements changed through a view", ".fill("), ("a list extended", ".extend("),
  ("a test of a length", "if len("),
  ("the least of some numbers", "min("), ("the greatest of some numbers", "max("),
  ("a quotient with its rest", "divmod("), ("a test of all elements", "all("), ("a test of any element", "any("),
  ("a sorted list", "sort("), ("a list from its end", "reversed("), ("counted elements", "enumerate("),
  ("two lists side by side", "zip("),
  ("a dictionary", ": Dict["), ("a dictionary literal", "] = {"), ("a value or one instead", ".get("),
  ("an entry taken out", ".pop("), ("entries added", ".update("), ("two dictionaries joined", " |"),
  ("a loop over entries", ".items()"), ("a loop over values", ".values()"), ("a key in a dictionary", " in d"),
  ("a constant of the file", "comptime C0"), ("a constant of a function", "    comptime k"),
  ("a number in brackets", "[n0: Int"), ("a truth value in brackets", "b0: Bool]"),
  ("a choice at compile time", "comptime if "), ("a repetition at compile time", "comptime for "),
  ("a fold into the checksum", "h = h * 31 + "), ("a function's checkpoint", "print(\"f0\", h)")]

/-- Whether a line of the text `t` takes a tuple apart, `a, b = e`. -/
def unpacks (t : String) : Bool := (t.splitOn "\n").any fun line =>
  match line.splitOn " = " with
  | [names, _] => !names.contains '(' && !names.contains ':' && (names.splitOn ", ").length > 1
  | _ => false

/-- Whether a line of the program holds a list comprehension: a `for` that
does not begin the line. -/
def comprehends (t : String) : Bool := (t.splitOn "\n").any fun line =>
  (line.trimAscii.copy.splitOn " for ").length > 1

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let texts := seeds.filterMap fun seed => (runG Full.genProgram seed).map (·.print)
  let rare := constructs.filter fun (_, piece) =>
    (texts.filter fun t => (t.splitOn piece).length > 1).length * 20 < texts.length
  unless rare.isEmpty do
    throwError m!"fewer than one in twenty generated programs use " ++
      ", ".intercalate (rare.map (·.1))
  unless (texts.filter unpacks).length * 20 ≥ texts.length do
    throwError "fewer than one in twenty generated programs take a tuple apart"
  unless (texts.filter comprehends).length * 20 ≥ texts.length do
    throwError "fewer than one in twenty generated programs use a list comprehension"

-- In the verbose mode, the programs are still defined.
#guard (List.range 20).all fun seed =>
  (runG (Full.genProgram { verbose := true }) seed).any fun p => (defined p).isSome

/-- A property to shrink for: the program prints a line that holds `-`. -/
def printsNegative (_ : Program) : Outcome → Bool
  | .finished out => out.any (·.contains '-')
  | _ => false

/-- The number of lines of the program's text: its size. -/
def size (prog : Program) : Nat := (prog.print.splitOn "\n").length

/-- The first generated program that has the property `printsNegative`. -/
def withNegative : Option Program :=
  (List.range 20).findSome? fun seed => (runG Full.genProgram seed).filter fun p =>
    (defined p).any (printsNegative p)

-- Shrinking a generated program for `printsNegative` keeps it defined and
-- with the property, and makes it smaller.
#guard withNegative.isSome
#guard withNegative.all fun p =>
  let q := shrink printsNegative p 200
  (defined q).any (printsNegative q) && size q < size p

end MojoGrimoireTest.Gen.Full
