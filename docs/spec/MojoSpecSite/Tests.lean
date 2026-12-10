import MojoSpecSite
import MojoSpecSite.Fingerprint
import MojoSpecSite.Readable
import MojoSpecSite.Pins
import MojoSpecSite.Appendix

/-!
Tests of the fingerprints, of the pins blocks, of the module checks, of
where a readable section hides each item's Lean, and of the order and
shape of the entry files of Appendix A. They run when the
`MojoSpecSite` library builds, so `scripts/build-spec.sh` runs them.
-/

namespace MojoSpecSite.Tests

open Verso.Genre Manual

private instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

/-! The fingerprint of a module's code does not depend on the order of its declarations. -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let print := moduleFingerprint env
  unless print #[``Nat.add, ``Nat.succ] == print #[``Nat.succ, ``Nat.add] do
    throwError "the order of the declarations changes a module's fingerprint"
  if print #[``Nat.add, ``Nat.succ] == print #[``Nat.add] then
    throwError "a module's fingerprint misses a declaration"
  unless print #[`Nat.noSuchDeclaration] == .error `Nat.noSuchDeclaration do
    throwError "a module's fingerprint accepts a name that is no declaration"

/-! Every module under `lean/MojoGrimoire` is included in the document. -/

#guard moduleOfPath "lean/MojoGrimoire/Core/Ops.lean" == "MojoGrimoire.Core.Ops"

#guard includedModules
  "{includeReadable \".\" MojoGrimoire.Core.Ops \"Core ops\" MojoSpec.Core.Ops (level := 2)}\n\
   prose that names MojoGrimoire.Other\n\
   {includeLiterate \".\" MojoGrimoire.Execution.PoisonUB \"Poison\" (level := 2)}\n" ==
  #["MojoGrimoire.Core.Ops", "MojoGrimoire.Execution.PoisonUB"]

#guard (moduleErrors #["lean/MojoGrimoire/A.lean", "lean/MojoGrimoire/B/C.lean"] #[]
  "{includeReadable \".\" MojoGrimoire.A \"A\" MojoSpec.A (level := 2)}\n").size == 1

#guard moduleErrors #["lean/MojoGrimoire/A.lean"] #[]
  "{includeLiterate \".\" MojoGrimoire.A \"A\" (level := 2)}\n" == #[]

/-! A module of the implementation is left out, and must exist and not be included. -/

#guard moduleErrors #["lean/MojoGrimoire/A.lean", "lean/MojoGrimoire/B.lean"] #["MojoGrimoire.B"]
  "{includeReadable \".\" MojoGrimoire.A \"A\" MojoSpec.A (level := 2)}\n" == #[]

#guard (moduleErrors #["lean/MojoGrimoire/A.lean"] #["MojoGrimoire.A"]
  "{includeReadable \".\" MojoGrimoire.A \"A\" MojoSpec.A (level := 2)}\n").size == 1

#guard (moduleErrors #["lean/MojoGrimoire/A.lean"] #["MojoGrimoire.Gone"]
  "{includeReadable \".\" MojoGrimoire.A \"A\" MojoSpec.A (level := 2)}\n").size == 1

#guard includedDocs "# Intro\n{include 1 MojoSpec.Chapters.Execution}\nprose {include 1 X}\n" ==
  #["MojoSpec.Chapters.Execution"]

#guard docPath "MojoSpec.Chapters.Execution" == "MojoSpec/Chapters/Execution.lean"

/-!
A readable section hides the Lean of an item that defines nothing under the
block of the declaration it belongs to (#181).
-/

private def cmd (kind : String) (defines : Array Lean.Name := #[]) : VersoLiterate.ModuleItem' :=
  { range := none, kind := (`Lean.Parser.Command).str kind, defines, code := #[] }

private def decl (n : Lean.Name) := cmd "declaration" #[n]
private def anonymous := cmd "declaration"

-- An anonymous instance goes with the declaration before it, with the namespace between them.
#guard leanOwners #[decl `SetM, cmd "namespace", anonymous, anonymous, cmd "end", decl `Stuck] ==
  #[some 0, some 0, some 0, some 0, some 0, some 5]
-- So do a `#guard`, an `example`, an `infix` and an `export`.
#guard leanOwners #[decl `f, cmd "guardCmd", anonymous, cmd "mixfix", cmd "export", decl `g] ==
  #[some 0, some 0, some 0, some 0, some 0, some 5]
-- What opens a scope, or adds syntax, goes with the declaration after it.
#guard leanOwners #[decl `f, cmd "end", cmd "namespace", cmd "section", cmd "variable",
    cmd "open", cmd "omit", cmd "include", cmd "set_option", cmd "universe", cmd "macro",
    cmd "macro_rules", cmd "syntax", cmd "syntaxCat", cmd "elab", cmd "elab_rules", decl `g] ==
  #[some 0, some 0] ++ Array.replicate 15 (some 16)
-- Module docs between a declaration and an item send the item to the next declaration.
#guard leanOwners #[decl `f, cmd "moduleDoc", cmd "guardCmd", decl `g] ==
  #[some 0, some 3, some 3, some 3]
-- With no declaration before, an item goes with the next one; with none after, with the last one.
#guard leanOwners #[cmd "namespace", anonymous, decl `f, cmd "guardCmd", cmd "namespace"] ==
  #[some 2, some 2, some 2, some 2, some 2]
-- Module docs after the last declaration leave what follows them with no owner.
#guard leanOwners #[decl `f, cmd "guardCmd", cmd "moduleDoc", cmd "guardCmd", cmd "end"] ==
  #[some 0, some 0, none, none, none]
-- With no declaration at all, no item has an owner.
#guard leanOwners #[cmd "namespace", anonymous] == #[none, none]

/-! The prose check finds the software's names and citations outside code, and skips the introduction and Appendix A. -/

#guard wordsOf "the compiler's rule, a_b" == #["the", "compiler", "s", "rule", "a", "b"]
#guard withoutCode "see `checker` here" == "see           here"
#guard lineProblems "as the compiler does (#12)" ==
  #["it names the compiler", "it cites an issue"]
#guard lineProblems "a C# name, ADR-2026-11-15-1907" == #["it cites an ADR"]
#guard (proseErrors "f" "#doc x\n\nThe checker.\n```\nparser\n```\n`driver`\n").size == 1
#guard (proseErrors "f" "#doc x\nThe compiler.\n# Structure\nok\n# Appendix A: x\ncompiler #1\n"
  (chapters := true)).size == 0
#guard (proseErrors "f" "#doc x\n# Structure\nthe interpreter\n" (chapters := true)).size == 1

/-! A pins block holds one declaration and its fingerprint per line, with comments and blank lines. -/

#guard parsePins "# A comment\n\nMojoGrimoire.f 123\n\n  MojoGrimoire.g 45  \n" ==
  .ok #[(`MojoGrimoire.f, "123"), (`MojoGrimoire.g, "45")]
#guard (parsePins "MojoGrimoire.f 123\nMojoGrimoire.f 123\n" matches .error _)
#guard (parsePins "MojoGrimoire.f\n" matches .error _)
#guard (parsePins "MojoGrimoire.f 12a\n" matches .error _)
#guard (parsePins "MojoGrimoire.f 1 2\n" matches .error _)
#guard parsePins "" == .ok #[]

/-! The entry files of Appendix A come in the order of their leading numbers, then of their names. -/

#guard #["126-b.md", "93-a.md", "d-0002-c.md", "1000-d.md", "126-a.md", "a.md"].qsort entryBefore ==
  #["93-a.md", "126-a.md", "126-b.md", "1000-d.md", "a.md", "d-0002-c.md"]

/-- The problem with the Markdown `md` as an entry file whose entries have headings of level `level`. -/
def problemOf (md : String) (level : Nat) : Option String :=
  (MD4Lean.parse md).bind (entryProblem ·.blocks level)

#guard problemOf "# An entry\n\nText.\n\n## A part of it\n" 1 == none
#guard problemOf "## An entry\n" 2 == none
#guard (problemOf "Text first.\n\n# An entry\n" 1).isSome
#guard (problemOf "# One\n\n# Two\n" 1).isSome
#guard (problemOf "## One\n\n# Above it\n" 2).isSome
#guard (problemOf "" 1).isSome

end MojoSpecSite.Tests
