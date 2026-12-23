import Lean

/-!
The fingerprint of a Lean declaration, which a readable block pins so that it
cannot drift from the Lean it explains (ADR-2026-11-15-2030). It covers what
a declaration says, as its author wrote it (ADR-2026-11-15-2030):

* a theorem: its statement, and not its proof;
* a definition: its type and its source text, without comments, blank lines
  and blanks at the end of a line;
* an inductive type: its type and each constructor's name and type, and for
  a structure, the default value of each field.

A definition counts by its text, not by the term that Lean compiles it to.
Such a term spells out what the text leaves to other declarations: a match
with a `_` arm lists every constructor that `_` stands for, and
`{ s with x := 1 }` every other field of the structure. Pinned to its term, a
definition changed whenever such a type gained a constructor or a field, and
two PRs that each touched the type changed the same lines of the spec. A
declaration that another refers to counts by its name there: a readable block
that restates one pins it as well, with `(pin := …)`.

The layout of a definition counts, since indentation can carry meaning. Its
type is hashed as a term, so that what a `variable` line adds to it counts.
-/

open Lean

namespace MojoSpecSite

/--
The Lean code `s` without its comments, blank lines and blanks at the end of
a line. A comment sign inside a string literal is part of the code.
-/
def codeText (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let at' (i : Nat) (c : Char) : Bool := cs[i]? == some c
  let mut out := ""
  let mut i := 0
  let mut depth := 0
  while i < cs.size do
    let c := cs[i]!
    if at' i '/' && at' (i + 1) '-' then
      depth := depth + 1
      i := i + 2
    else if depth > 0 then
      if c == '-' && at' (i + 1) '/' then
        depth := depth - 1
        i := i + 2
      else
        if c == '\n' then out := out.push c
        i := i + 1
    else if c == '-' && at' (i + 1) '-' then
      while i < cs.size && !at' i '\n' do i := i + 1
    else if c == '\'' && at' (i + 1) '"' && at' (i + 2) '\'' then
      out := out ++ "'\"'"
      i := i + 3
    else if c == '"' then
      out := out.push c
      i := i + 1
      while i < cs.size && !at' i '"' do
        out := out.push cs[i]!
        if at' i '\\' then
          if let some e := cs[i + 1]? then out := out.push e
          i := i + 1
        i := i + 1
      out := out.push '"'
      i := i + 1
    else
      out := out.push c
      i := i + 1
  let lines := (out.trimAscii.copy.splitOn "\n").map (·.trimAsciiEnd.copy)
  return "\n".intercalate (lines.filter (!·.isEmpty))

/-- The file of the Lean module `mod` of `lean/`, from `docs/spec/`, where Lake builds the spec. -/
def sourceFile (mod : Name) : System.FilePath :=
  (mod.components.foldl (· / ·.toString) ("../../lean" : System.FilePath)).addExtension "lean"

/--
The source text of the declaration `n`: from its module's file, or from the
text being elaborated when `n` is not imported. None when Lean records no
place for `n`.
-/
def source? (n : Name) : CoreM (Option String) := do
  let some r ← findDeclarationRanges? n | return none
  let env ← getEnv
  let map ← match env.getModuleIdxFor? n with
    | some i => pure (← IO.FS.readFile (sourceFile env.header.moduleNames[i.toNat]!)).toFileMap
    | none => getFileMap
  return some (String.Pos.Raw.extract map.source (map.ofPosition r.range.pos) (map.ofPosition r.range.endPos))

/-- The hash of what the declaration `n` says, or none when there is no such declaration. -/
def declHash (n : Name) : CoreM (Option UInt64) := do
  let env ← getEnv
  let some ci := env.find? n | return none
  let base := hash ci.type
  match ci with
  | .defnInfo _ | .opaqueInfo _ =>
    let some text ← source? n | throwError "Lean records no source text for {n}, so it cannot be pinned"
    return mixHash base (hash (codeText text))
  | .inductInfo v =>
    let withCtors := v.ctors.foldl (init := base) fun h c =>
      match env.find? c with
      | some cc => mixHash h (mixHash (hash c) (hash cc.type))
      | none => mixHash h (hash c)
    let fields := if isStructure env n then getStructureFields env n else #[]
    let withDefaults := fields.foldl (init := withCtors) fun h f =>
      match env.find? (n ++ f ++ `_default) with
      | some (.defnInfo d) => mixHash h (mixHash (hash f) (hash d.value))
      | _ => h
    return withDefaults
  | _ => return base

/--
The fingerprint of the declaration `n` in decimal digits, or none when there
is no such declaration. Decimal, so that no run of hex letters reads as a
misspelt word to the `typos` hook.
-/
def fingerprint (n : Name) : CoreM (Option String) :=
  return (← declHash n).map (toString <| mixHash 7 ·)

end MojoSpecSite
