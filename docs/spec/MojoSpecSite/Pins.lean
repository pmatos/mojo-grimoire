import Lean

/-!
The pins of a readable document: one line per Lean declaration that its
readable blocks explain or restate, with that declaration's fingerprint
(`MojoSpecSite.Fingerprint`). They are in a `pins` code block at the end of
the document:

````
```pins
MojoGrimoire.Check.checkStmt 5967781224223278809

MojoGrimoire.Check.checkBlock 1239847120398471
```
````

A line that starts with `#` is a comment. Each declaration has its own line,
and a blank line separates two of them, so that two PRs that change
different declarations change lines that git merges without a conflict,
and the merged pins are right for both (ADR-2026-12-09-1922). A pin covers
the declaration's readable block, and the module docs of its module. The
block is in the document itself, so that a change to a pin rebuilds only
that document.
-/

namespace MojoSpecSite

/--
The pins of the text `text` of a pins block, in order, or the first problem
with it: a line that is not a declaration's name and its fingerprint, or a
declaration pinned twice.
-/
def parsePins (text : String) : Except String (Array (Lean.Name × String)) := do
  let mut out := #[]
  let mut lineNo := 0
  for line in text.splitOn "\n" do
    lineNo := lineNo + 1
    let line := line.trimAscii.copy
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn " " with
    | [name, pin] =>
      unless !pin.isEmpty && pin.all Char.isDigit do
        throw s!"line {lineNo}: {pin} is no fingerprint: a fingerprint is decimal digits"
      let n := name.toName
      if n.isAnonymous then throw s!"line {lineNo}: {name} is no declaration's name"
      if out.any (·.1 == n) then throw s!"line {lineNo}: {name} is pinned twice"
      out := out.push (n, pin)
    | _ => throw s!"line {lineNo}: a pin is a declaration's name and its fingerprint, with one space between"
  return out

/-- A pins block's line for the declaration `n` with the fingerprint `pin`. -/
def pinLine (n : Lean.Name) (pin : String) : String :=
  s!"{n} {pin}"

end MojoSpecSite
