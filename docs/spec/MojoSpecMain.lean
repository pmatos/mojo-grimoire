import VersoManual
import MojoSpec
import MojoSpecSite

open Verso.Genre Manual
open Verso.Output Html

/--
The line on every page that names the commit the document was built from.
`scripts/build-spec.sh` sets `MOJOSPEC_COMMIT`, and `MOJOSPEC_COMMIT_URL` when
the commit has a web page. They are read when the document is rendered, not
when it is elaborated, so a warm build never shows a stale commit.
-/
def builtFrom : IO (Array Html) := do
  let some commit ← IO.getEnv "MOJOSPEC_COMMIT" | return #[]
  let name : Html := html%{<code>{commit}</code>}
  let name := match ← IO.getEnv "MOJOSPEC_COMMIT_URL" with
    | some url => html%{<a href={url}>{name}</a>}
    | none => name
  return #[html%{<p class="mojo-built-from"><small>Built from commit {name}.</small></p>}]

/--
Renders the document, once `MojoSpecSite.prepare` has checked that it
includes every module of the language. It runs in `docs/spec/`, two levels
below the repository's root.
-/
def main (args : List String) : IO UInt32 := do
  let report (errors : Array String) : IO UInt32 := do
    errors.forM (IO.eprintln ·)
    return 1
  match ← MojoSpecSite.prepare "../.." (%doc MojoSpec) with
  | .error errors => report errors
  | .ok doc =>
    let config : RenderConfig := {
      extraContents := ← builtFrom
      extraCss := {CSS.mk MojoSpecSite.headingCss}
    }
    manualMain doc (options := args) (config := config)
