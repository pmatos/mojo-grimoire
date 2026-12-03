import VersoManual
import MojoSpecSite.Sources
import MojoSpecSite.Modules
import MojoSpecSite.Prose

/-!
What `mojospec` checks before Verso renders the document: that it includes
every module of the language (`docs/decisions/spec.md#module-docs-and-every-module`),
and that its prose documents the language, not the software
(`docs/decisions/spec.md#the-spec-documents-the-language`).
-/

open Verso.Genre Manual

namespace MojoSpecSite

/--
The style of a section title's permalink icon on a narrow screen, up to the
700px at which Verso's own style changes. Verso, at `v4.36.0`, positions the
icon's link absolutely and shows it only on hover. So the icon takes no room in
the line, sticks out past the end of a title that fills its line, and the page
scrolls sideways. Here the icon is in the flow of the line and always shown, as
Verso shows its block permalinks on a narrow screen. A word joiner keeps it on
the line of the title's last word; it moves alone only after a space. Re-check
this rule when Verso is bumped.
-/
def headingCss : String :=
  let icon := ":is(h1, h2, h3, h4, h5, h6) > .permalink-widget.inline"
  "@media screen and (max-width: 700px) {\n" ++
  s!"  {icon} \{ opacity: 1; }\n" ++
  s!"  {icon}::before \{ content: \"\\2060\"; }\n" ++
  s!"  {icon} > a \{ position: static; }\n" ++
  "}\n"

/--
The document `doc`, once the modules of the repository at `root` are
checked and its prose read. Fails with one message per module that the
document leaves out wrongly or includes wrongly, and per problem of its prose.
-/
def prepare (root : System.FilePath) (doc : Verso.Doc.Part Manual) : IO (Except (Array String) (Verso.Doc.Part Manual)) := do
  let errors := (← checkModules root) ++ (← checkProse root)
  return if errors.isEmpty then .ok doc else .error errors

end MojoSpecSite
