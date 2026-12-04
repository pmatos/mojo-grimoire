import VersoManual
import MojoGrimoire
import MojoSpecSite.ReadableElab
import MojoSpec.ReadableDocs

open Verso.Genre Manual
open MojoSpecSite

/-!
The chapter on soundness. It includes the section of each module under
`MojoGrimoire.Soundness`, which keeps the root document within the
20,000-byte budget (ADR-2026-11-15-1901).
-/

#doc (Manual) "Soundness" =>

Soundness states what validation guarantees about execution: a run of a
valid program never gets stuck. It ends, runs out of steps, or stops with
one of the errors that execution defines. The statement is made for one
fragment of the language at a time, and so far it is proved for the
fragments below.

{includeReadable "." MojoGrimoire.Soundness.Statement "The statement" MojoSpec.Soundness.Statement (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Frame "Validation and the store" MojoSpec.Soundness.Frame (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarOperators "Scalar operators" MojoSpec.Soundness.ScalarOperators (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarElab "Destruction in scalar programs" MojoSpec.Soundness.ScalarElab (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarRead "Scalar reads" MojoSpec.Soundness.ScalarRead (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheck "Validity of scalar variable reads" MojoSpec.Soundness.ScalarCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarTyping "Scalar expression types" MojoSpec.Soundness.ScalarTyping (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ReadOnly "Read-only evaluation" MojoSpec.Soundness.ReadOnly (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarOperand "Scalar operands and delayed reads" MojoSpec.Soundness.ScalarOperand (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarLogic "Short-circuit evaluation on scalars" MojoSpec.Soundness.ScalarLogic (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarEval "Preservation of scalar expression types" MojoSpec.Soundness.ScalarEval (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.CheckerReads "Validation that preserves local bindings" MojoSpec.Soundness.CheckerReads (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckOperand "Types and uses of scalar operands" MojoSpec.Soundness.ScalarCheckOperand (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarUnaryCheck "Variable reads and unary operator types" MojoSpec.Soundness.ScalarUnaryCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Source "Soundness of accepted source programs" MojoSpec.Soundness.Source (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Execution "Stateful execution at every budget" MojoSpec.Soundness.Execution (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarFrame "Scalar local frames" MojoSpec.Soundness.ScalarFrame (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStore "Assignments to scalar storage" MojoSpec.Soundness.ScalarStore (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarBinaryOperands "Binary operands and delayed variable reads" MojoSpec.Soundness.ScalarBinaryOperands (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckExpr "Types of scalar expressions" MojoSpec.Soundness.ScalarCheckExpr (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarLocals "Executing local declarations and assignments" MojoSpec.Soundness.ScalarLocals (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrint "Printing scalar arguments" MojoSpec.Soundness.ScalarPrint (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCleanup "Function-exit cleanup of scalar locals" MojoSpec.Soundness.ScalarCleanup (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStmtExpr "Scalar expressions in statements" MojoSpec.Soundness.ScalarStmtExpr (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWeaker "Weakening scalar initialization facts" MojoSpec.Soundness.ScalarWeaker (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarJoin "Initialization after scalar control-flow joins" MojoSpec.Soundness.ScalarJoin (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarScope "Execution of scalar blocks" MojoSpec.Soundness.ScalarScope (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarControl "Execution of scalar branches and loops" MojoSpec.Soundness.ScalarControl (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarDeclCheck "Checking scalar declarations" MojoSpec.Soundness.ScalarDeclCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrintCheck "Checking the arguments of print" MojoSpec.Soundness.ScalarPrintCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWrites "Assignments to outer scalar locals" MojoSpec.Soundness.ScalarWrites (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWritesJoin "Effects of branches and repeated loop checks" MojoSpec.Soundness.ScalarWritesJoin (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarLoopCheck "Checking scalar loop backedges" MojoSpec.Soundness.ScalarLoopCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckState "Source names in scalar frames" MojoSpec.Soundness.ScalarCheckState (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarScopeCheck "Checking scalar scope exits" MojoSpec.Soundness.ScalarScopeCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStateEq "Equality of scalar loop-head states" MojoSpec.Soundness.ScalarStateEq (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWriteEffect "Filling an owned scalar cell" MojoSpec.Soundness.ScalarWriteEffect (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarAssignCheck "Checking a whole scalar assignment" MojoSpec.Soundness.ScalarAssignCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarControlEffect "Executing joined branches and loop heads" MojoSpec.Soundness.ScalarControlEffect (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarSimple "Checking and executing simple scalar statements" MojoSpec.Soundness.ScalarSimple (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWhileCheck "Checking scalar while loops" MojoSpec.Soundness.ScalarWhileCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.CheckMain "Checking the entry point" MojoSpec.Soundness.CheckMain (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarEntry "Scalar source programs" MojoSpec.Soundness.ScalarEntry (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RunMain "Running main and its final cleanup" MojoSpec.Soundness.RunMain (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarBlockCheck "Checking scalar blocks and nested scopes" MojoSpec.Soundness.ScalarBlockCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarMain "Soundness for integer and Boolean programs" MojoSpec.Soundness.ScalarMain (level := 1)}
