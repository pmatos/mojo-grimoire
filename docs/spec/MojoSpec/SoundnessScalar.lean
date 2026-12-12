import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.Frame
import MojoSpec.Soundness.ScalarOperators
import MojoSpec.Soundness.ScalarProgram
import MojoSpec.Soundness.ScalarRead
import MojoSpec.Soundness.ScalarCheck
import MojoSpec.Soundness.ScalarTyping
import MojoSpec.Soundness.ReadOnly
import MojoSpec.Soundness.ScalarOperand
import MojoSpec.Soundness.LoadFirst
import MojoSpec.Soundness.ScalarArgs
import MojoSpec.Soundness.Runs
import MojoSpec.Soundness.ScalarOrder
import MojoSpec.Soundness.ScalarBind
import MojoSpec.Soundness.ScalarCallValue
import MojoSpec.Soundness.ScalarPrintValue
import MojoSpec.Soundness.ScalarLen
import MojoSpec.Soundness.FlowLiteral
import MojoSpec.Soundness.ScalarEval
import MojoSpec.Soundness.CheckerReads
import MojoSpec.Soundness.ScalarMutCheck
import MojoSpec.Soundness.ScalarExclusive
import MojoSpec.Soundness.ScalarArgCheck
import MojoSpec.Soundness.ScalarCallOperand
import MojoSpec.Soundness.ScalarPrintOperand
import MojoSpec.Soundness.ScalarCheckOperand
import MojoSpec.Soundness.ScalarUnaryCheck
import MojoSpec.Soundness.Execution
import MojoSpec.Soundness.CallStore
import MojoSpec.Soundness.CallFrame
import MojoSpec.Soundness.FrameCell
import MojoSpec.Soundness.ScalarFrame
import MojoSpec.Soundness.ScalarStore
import MojoSpec.Soundness.ScalarBinaryOperands
import MojoSpec.Soundness.ScalarCheckExpr
import MojoSpec.Soundness.ScalarLocals
import MojoSpec.Soundness.ScalarPrint
import MojoSpec.Soundness.ScalarCleanup
import MojoSpec.Soundness.ScalarStmtExpr
import MojoSpec.Soundness.ScalarWeaker
import MojoSpec.Soundness.ScalarJoin
import MojoSpec.Soundness.ScalarScope
import MojoSpec.Soundness.ScalarControl
import MojoSpec.Soundness.ScalarCall
import MojoSpec.Soundness.ScalarReturn
import MojoSpec.Soundness.ScalarDeclCheck
import MojoSpec.Soundness.ScalarPrintPlaces
import MojoSpec.Soundness.ScalarPrintCheck
import MojoSpec.Soundness.ScalarWrites
import MojoSpec.Soundness.ScalarWritesJoin
import MojoSpec.Soundness.ScalarCheckState
import MojoSpec.Soundness.ScalarScopeCheck
import MojoSpec.Soundness.ScalarStateEq
import MojoSpec.Soundness.ScalarWriteEffect
import MojoSpec.Soundness.ScalarAssignCheck
import MojoSpec.Soundness.ScalarControlEffect
import MojoSpec.Soundness.ScalarSimple
import MojoSpec.Soundness.ScalarDiscardDecl
import MojoSpec.Soundness.ScalarCallCheck
import MojoSpec.Soundness.ScalarReturnCheck
import MojoSpec.Soundness.ScalarWhileCheck
import MojoSpec.Soundness.CheckFunctions
import MojoSpec.Soundness.ScalarEntry
import MojoSpec.Soundness.RunMain
import MojoSpec.Soundness.ScalarBranchCheck
import MojoSpec.Soundness.ScalarBlockCheck

open Verso.Genre Manual
open MojoSpecSite

/-!
The sections of soundness on scalar code and calls: the `Scalar*` modules
under `MojoGrimoire.Soundness`, but the soundness theorems and the `*Elab`
modules, and those on execution, the store and validation in general, such
as `Runs`, `CallFrame` and `CheckFunctions`.
A new section goes in reading order (`docs/decisions/spec.md#every-module-from-the-first`).
-/

#doc (Manual) "Soundness of scalar code and calls" =>

{includeReadable "." MojoGrimoire.Soundness.Frame "Store slots" MojoSpec.Soundness.Frame (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarOperators "Scalar operators" MojoSpec.Soundness.ScalarOperators (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarProgram "Functions of the fragment" MojoSpec.Soundness.ScalarProgram (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarRead "Scalar reads" MojoSpec.Soundness.ScalarRead (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheck "Validity of scalar variable reads" MojoSpec.Soundness.ScalarCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarTyping "Scalar expression types" MojoSpec.Soundness.ScalarTyping (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ReadOnly "Read-only evaluation" MojoSpec.Soundness.ReadOnly (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarOperand "Scalar operands and delayed reads" MojoSpec.Soundness.ScalarOperand (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.LoadFirst "Reading the operands of an operation" MojoSpec.Soundness.LoadFirst (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarArgs "Evaluating the arguments of a call" MojoSpec.Soundness.ScalarArgs (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Runs "Runs and the machine they leave" MojoSpec.Soundness.Runs (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarOrder "The order of evaluation" MojoSpec.Soundness.ScalarOrder (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarBind "Binding the parameters of a call" MojoSpec.Soundness.ScalarBind (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCallValue "Evaluating a call" MojoSpec.Soundness.ScalarCallValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrintValue "Evaluating print used as a value" MojoSpec.Soundness.ScalarPrintValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarLen "The standard library's `len`" MojoSpec.Soundness.ScalarLen (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.FlowLiteral "Execution of literal tests" MojoSpec.Soundness.FlowLiteral (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarEval "Preservation of scalar expression types" MojoSpec.Soundness.ScalarEval (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.CheckerReads "Validation that preserves local bindings" MojoSpec.Soundness.CheckerReads (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarMutCheck "Validating the `mut` arguments of a call" MojoSpec.Soundness.ScalarMutCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarExclusive "Validating the exclusivity of the `mut` arguments of a call" MojoSpec.Soundness.ScalarExclusive (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarArgCheck "Validating the arguments of a call" MojoSpec.Soundness.ScalarArgCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCallOperand "Validating a call inside an expression" MojoSpec.Soundness.ScalarCallOperand (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrintOperand "Validating print used as a value" MojoSpec.Soundness.ScalarPrintOperand (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckOperand "Types and uses of scalar operands" MojoSpec.Soundness.ScalarCheckOperand (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarUnaryCheck "Variable reads and unary operator types" MojoSpec.Soundness.ScalarUnaryCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Execution "Stateful execution at every budget" MojoSpec.Soundness.Execution (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.CallStore "The store a run leaves" MojoSpec.Soundness.CallStore (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.CallFrame "Calls and the cells of the caller" MojoSpec.Soundness.CallFrame (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.FrameCell "The cells of frame variables" MojoSpec.Soundness.FrameCell (level := 1)}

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

{includeReadable "." MojoGrimoire.Soundness.ScalarCall "Executing an expression statement" MojoSpec.Soundness.ScalarCall (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarReturn "Executing a return" MojoSpec.Soundness.ScalarReturn (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarDeclCheck "Checking scalar declarations" MojoSpec.Soundness.ScalarDeclCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrintPlaces "The places of print's arguments" MojoSpec.Soundness.ScalarPrintPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrintCheck "Checking the arguments of print" MojoSpec.Soundness.ScalarPrintCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWrites "Assignments to outer scalar locals" MojoSpec.Soundness.ScalarWrites (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWritesJoin "Effects of branches and repeated loop checks" MojoSpec.Soundness.ScalarWritesJoin (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckState "Source names in scalar frames" MojoSpec.Soundness.ScalarCheckState (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarScopeCheck "Checking scalar scope exits" MojoSpec.Soundness.ScalarScopeCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStateEq "Equality of scalar loop-head states" MojoSpec.Soundness.ScalarStateEq (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWriteEffect "Filling an owned scalar cell" MojoSpec.Soundness.ScalarWriteEffect (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarAssignCheck "Checking a whole scalar assignment" MojoSpec.Soundness.ScalarAssignCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarControlEffect "Executing joined branches and loop heads" MojoSpec.Soundness.ScalarControlEffect (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarSimple "Checking and executing simple scalar statements" MojoSpec.Soundness.ScalarSimple (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarDiscardDecl "Running a typed discard" MojoSpec.Soundness.ScalarDiscardDecl (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCallCheck "Validating an expression statement" MojoSpec.Soundness.ScalarCallCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarReturnCheck "Validating a return" MojoSpec.Soundness.ScalarReturnCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWhileCheck "Checking scalar while loops" MojoSpec.Soundness.ScalarWhileCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.CheckFunctions "Checking every function" MojoSpec.Soundness.CheckFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarEntry "Source programs of the fragment" MojoSpec.Soundness.ScalarEntry (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RunMain "Calling a function and running main" MojoSpec.Soundness.RunMain (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarBranchCheck "Reachable scalar branches" MojoSpec.Soundness.ScalarBranchCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarBlockCheck "Checking scalar blocks and nested scopes" MojoSpec.Soundness.ScalarBlockCheck (level := 1)}
