import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.ListValue
import MojoSpec.Soundness.ListLen
import MojoSpec.Soundness.ListIndex
import MojoSpec.Soundness.ListLenCheck
import MojoSpec.Soundness.ListIndexCheck
import MojoSpec.Soundness.ListLiteral
import MojoSpec.Soundness.ListDeclCheck
import MojoSpec.Soundness.ListUseGrammar
import MojoSpec.Soundness.ListStore
import MojoSpec.Soundness.ListElementWrite
import MojoSpec.Soundness.ListElementWriteCheck
import MojoSpec.Soundness.ListMethodFrame
import MojoSpec.Soundness.ListMethodRun
import MojoSpec.Soundness.ListMethodCheck
import MojoSpec.Soundness.ListMethodStmt
import MojoSpec.Soundness.ListAssign
import MojoSpec.Soundness.ListChecked
import MojoSpec.Soundness.ListElementBorrow
import MojoSpec.Soundness.ListTemporary

open Verso.Genre Manual
open MojoSpecSite

/-!
The sections of soundness on lists: the `List*` modules under
`MojoGrimoire.Soundness`, but the fragments, their soundness theorems and
the `*Elab` modules.
A new section goes in reading order (`docs/decisions/spec.md#every-module-from-the-first`).
-/

#doc (Manual) "Soundness of lists" =>

{includeReadable "." MojoGrimoire.Soundness.ListValue "Values of list locals" MojoSpec.Soundness.ListValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListLen "The standard library's `len` of a list" MojoSpec.Soundness.ListLen (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListIndex "Locating an element of a list" MojoSpec.Soundness.ListIndex (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListLenCheck "Validating `len` of a list" MojoSpec.Soundness.ListLenCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListIndexCheck "Validating an element of a list" MojoSpec.Soundness.ListIndexCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListLiteral "List literals" MojoSpec.Soundness.ListLiteral (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListDeclCheck "Validating a list declaration" MojoSpec.Soundness.ListDeclCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListUseGrammar "List names in scalar expressions" MojoSpec.Soundness.ListUseGrammar (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListStore "Changes to a scalar list cell" MojoSpec.Soundness.ListStore (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListElementWrite "The order of an element assignment" MojoSpec.Soundness.ListElementWrite (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListElementWriteCheck "Validating a scalar list element assignment" MojoSpec.Soundness.ListElementWriteCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListMethodFrame "Evaluating the receiver and arguments of a list method" MojoSpec.Soundness.ListMethodFrame (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListMethodRun "Results of list changes" MojoSpec.Soundness.ListMethodRun (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListMethodCheck "Types of scalar list methods" MojoSpec.Soundness.ListMethodCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListMethodStmt "Declaring and changing list locals" MojoSpec.Soundness.ListMethodStmt (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListAssign "Assigning a list or a popped element" MojoSpec.Soundness.ListAssign (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListChecked "Borrowing list variables in a call" MojoSpec.Soundness.ListChecked (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListElementBorrow "Borrowing a list element for mutation" MojoSpec.Soundness.ListElementBorrow (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListTemporary "Passing a list literal for reading" MojoSpec.Soundness.ListTemporary (level := 1)}
