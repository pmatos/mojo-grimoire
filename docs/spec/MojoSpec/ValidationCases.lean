import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Check.ElementRead

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validation, case by case" =>

The rules of validation, restated one case or one kind of input at a
time. The soundness of each fragment rests on these cases.

{includeReadable "." MojoGrimoire.Check.ElementRead "Reading an element of a list variable" MojoSpec.Check.ElementRead (level := 1)}
