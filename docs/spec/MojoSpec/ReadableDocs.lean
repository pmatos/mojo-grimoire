import MojoSpec.Reference
import MojoSpec.Core.Types
import MojoSpec.Core.Syntax
import MojoSpec.Core.Equality
import MojoSpec.Core.Program
import MojoSpec.Core.Source
import MojoSpec.Check.Errors
import MojoSpec.Check.Env
import MojoSpec.Check.State
import MojoSpec.Check.Loc
import MojoSpec.Check.Fit
import MojoSpec.Check.Change
import MojoSpec.Check.Transfer
import MojoSpec.Check.Pass
import MojoSpec.Check.Operators
import MojoSpec.Check.Methods
import MojoSpec.Check.Folded
import MojoSpec.Check.Compare
import MojoSpec.Check.Logic
import MojoSpec.Check.Ownership
import MojoSpec.Check.Binary
import MojoSpec.Check.Elems
import MojoSpec.Check.Range
import MojoSpec.Check.Expr
import MojoSpec.Check.Ref
import MojoSpec.Check.Subscript
import MojoSpec.Check.Exit
import MojoSpec.Check.Stmt
import MojoSpec.Check.Block
import MojoSpec.Check.Resolve
import MojoSpec.Check.Program
import MojoSpec.Check.Instantiate
import MojoSpec.Check.Elaboration
import MojoSpec.Check.ElaborationSlots
import MojoSpec.Check.ElaborationLivenessInput
import MojoSpec.Check.ElaborationLiveness
import MojoSpec.Check.ElaborationFrame
import MojoSpec.Check.ElaborationEntry
import MojoSpec.Check.ElaborationFunctionExit
import MojoSpec.Check.ElaborationEmptyBody
import MojoSpec.Check.ElaborationPassBody
import MojoSpec.Check.ElaborationDecl
import MojoSpec.Check.ElaborationBodies
import MojoSpec.Check.ElaborationTypes
import MojoSpec.Check.ElaborationFlow
import MojoSpec.Check.ElaborationFoldedBodies
import MojoSpec.Check.ElaborationValidation
import MojoSpec.Check.ElaborationManagedProgram
import MojoSpec.Check.ElaborationFold
import MojoSpec.Check.ElaborationIndex
import MojoSpec.Elab.Live
import MojoSpec.Elab.Origins
import MojoSpec.Elab.Temps
import MojoSpec.Elab.Late
import MojoSpec.Elab.Operands
import MojoSpec.Elab.Operations
import MojoSpec.Elab.Elaborate
import MojoSpec.Elab.Strip
import MojoSpec.Elab.Source
import MojoSpec.Interp.Value
import MojoSpec.Interp.Machine
import MojoSpec.Interp.Args
import MojoSpec.Interp.Eval
import MojoSpec.Interp.Run
import MojoSpec.Soundness.Statement
import MojoSpec.Soundness.Frame
import MojoSpec.Soundness.ScalarOperators
import MojoSpec.Soundness.ScalarRead
import MojoSpec.Parse.Lexer
import MojoSpec.Parse.Parser
import MojoSpec.Parse.Expr
import MojoSpec.Parse.Stmt
import MojoSpec.Parse.HiddenTypes
import MojoSpec.Parse.SelfType
import MojoSpec.Parse.Dispatch
import MojoSpec.Parse.Compared
import MojoSpec.Parse.InferExpr
import MojoSpec.Parse.Infer
import MojoSpec.Parse.Subset
import MojoSpec.Driver.Main

/-!
The readable documents that `MojoSpec.lean` renders with `{includeReadable}`,
one per module of `lean/MojoGrimoire` (ADR-2026-11-15-2030). They are imported
here, not in `MojoSpec.lean`, so that the document stays within the file-size
budget (ADR-2026-11-15-1901) as modules are added. A new module adds the
import of its document here.
-/
