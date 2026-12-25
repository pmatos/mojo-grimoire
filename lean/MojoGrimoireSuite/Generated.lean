import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.Shrink
import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireSuite.Properties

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

namespace MojoGrimoireSuite.Generated

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Elab
  MojoGrimoire.Interp MojoGrimoireGen

/-- The seeds that every build checks. -/
def seeds : List Nat := List.range 200

/-- The text of the program generated from `seed`, and the properties that
the program breaks. -/
def problems (seed : Nat) : String × List String :=
  match runG Full.genProgram seed with
  | none => ("", ["the generator failed"])
  | some raw =>
    let prog := typed raw
    let outcome := run prog genFuel
    let checks : List (Bool × String) := [
      (raw.roundTrips, "the printer's round trip fails"),
      ((checkProgram prog).isOk, "it is rejected"),
      (rechecks prog, "it is accepted, but rejected after elaboration"),
      (match outcome with
        | .failed (.stuck _) _ => false
        | _ => true, "its run gets stuck"),
      ((defined raw).isSome, "it is not defined"),
      (match outcome with
        | .finished out => (out.getLast?.getD "").startsWith "main "
        | _ => true, "it does not end by printing its checksum")]
    (raw.print, checks.filterMap fun (ok, why) => if ok then none else some why)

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

/-- What the texts of the programs say too rarely: each construct that fewer
than one in twenty of them use. -/
def rare (texts : List String) : List String :=
  let named : List (String × (String → Bool)) :=
    constructs.map fun (name, piece) => (name, fun t => (t.splitOn piece).length > 1)
  let kinds := named ++ [("a tuple taken apart", unpacks), ("a list comprehension", comprehends)]
  (kinds.filter fun (_, uses) => (texts.filter uses).length * 20 < texts.length).map (·.1)

/-- The first generated program of at most 50 lines that has the
property `printsNegative`: shrinking a larger one can take minutes. -/
def withNegative : Unit → Option Program := fun _ =>
  (List.range 20).findSome? fun seed => (runG Full.genProgram seed).filter fun p =>
    size p ≤ 50 && (defined p).any (printsNegative p)

/-- Whether shrinking a generated program for `printsNegative` keeps it
defined and with the property, and makes it smaller. -/
def shrinks (_ : Unit) : Bool := (withNegative ()).any fun p =>
  let q := shrink printsNegative p 200
  (defined q).any (printsNegative q) && size q < size p

/-- Whether the programs are still defined in the verbose mode. -/
def verboseDefined (_ : Unit) : Bool := (List.range 20).all fun seed =>
  (runG (Full.genProgram { verbose := true }) seed).any fun p => (defined p).isSome

/-- Checks the generated programs, and fails with each one that breaks a
property, or with each construct that too few of them use. -/
def check : IO Unit := do
  let shrunk := Task.spawn fun _ => shrinks ()
  let verbose := Task.spawn fun _ => verboseDefined ()
  let checked := (seeds.map fun seed => Task.spawn fun _ => (seed, problems seed)).map Task.get
  let failures := checked.filter (!·.2.2.isEmpty)
  unless failures.isEmpty do
    throw (IO.userError (s!"{failures.length} generated programs break a property:\n" ++
      "\n".intercalate (failures.map fun (seed, text, why) =>
        s!"seed {seed}: {", ".intercalate why}\n{text}")))
  let rare := rare (checked.map (·.2.1))
  unless rare.isEmpty do
    throw (IO.userError s!"fewer than one in twenty generated programs use {", ".intercalate rare}")
  unless verbose.get do
    throw (IO.userError "a generated program of the verbose mode is not defined")
  unless shrunk.get do
    throw (IO.userError "shrinking a generated program does not make it smaller and keep its property")

end MojoGrimoireSuite.Generated
