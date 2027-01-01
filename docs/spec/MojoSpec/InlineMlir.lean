import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Core.MlirNames
import MojoSpec.Parse.InlineMlirText
import MojoSpec.Parse.InlineMlir
import MojoSpec.Core.IndexDialect
import MojoSpec.Parse.MlirCalls
import MojoSpec.Check.MlirErrors
import MojoSpec.Core.FoldedIndices
import MojoSpec.Comptime.MlirConstants
import MojoSpec.Comptime.KnownIndices

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

#doc (Manual) "Inline MLIR on indices" =>
%%%
tag := "inline-mlir"
%%%

The number types of Mojo are written in Mojo on top of MLIR, a language of operations on the
values of the machine. A program may use these operations too. This chapter defines the part for
indices: the type `__mlir_type.index`, whose values are integers of 64 bits, constants such as
`` __mlir_attr.`3:index` ``, and the operations of the dialect `index`, such as
`` __mlir_op.`index.add`(a, b) ``.

An index is copied and moved as a number is, and fits `TrivialRegisterPassable`. It has no members, no
operators and no conversions: `n.__mlir_index__()` gives the index of an integer, and
`Int(mlir_value=i)` the `Int` of an index. The values of all other types of MLIR, `i1` among them, are
outside the subset, and so are all other dialects.

{includeReadable "." MojoGrimoire.Core.MlirNames "The names of inline MLIR" MojoSpec.Core.MlirNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InlineMlirText "Texts of MLIR" MojoSpec.Parse.InlineMlirText (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InlineMlir "The forms of inline MLIR" MojoSpec.Parse.InlineMlir (level := 1)}

{includeReadable "." MojoGrimoire.Core.IndexDialect "Operations on indices" MojoSpec.Core.IndexDialect (level := 1)}

{includeReadable "." MojoGrimoire.Parse.MlirCalls "Inference of operations" MojoSpec.Parse.MlirCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.MlirErrors "The errors of inline MLIR" MojoSpec.Check.MlirErrors (level := 1)}

{includeReadable "." MojoGrimoire.Core.FoldedIndices "Operations that are constants" MojoSpec.Core.FoldedIndices (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.MlirConstants "Indices while the program is built" MojoSpec.Comptime.MlirConstants (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.KnownIndices "Operations in the place of a known call" MojoSpec.Comptime.KnownIndices (level := 1)}
