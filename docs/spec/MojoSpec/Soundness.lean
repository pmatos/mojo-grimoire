import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Soundness.Statement
import MojoSpec.Soundness.ListFragment
import MojoSpec.Soundness.ListFragmentV2
import MojoSpec.Soundness.Frame
import MojoSpec.Soundness.ScalarOperators
import MojoSpec.Soundness.ScalarProgram
import MojoSpec.Soundness.ScalarElab
import MojoSpec.Soundness.ListElab
import MojoSpec.Soundness.ListIndexElab
import MojoSpec.Soundness.ScalarRead
import MojoSpec.Soundness.ScalarCheck
import MojoSpec.Soundness.ScalarTyping
import MojoSpec.Soundness.ReadOnly
import MojoSpec.Soundness.ScalarOperand
import MojoSpec.Soundness.RefPlaces
import MojoSpec.Soundness.RefOrigins
import MojoSpec.Soundness.RefScope
import MojoSpec.Soundness.ListValue
import MojoSpec.Soundness.LoadFirst
import MojoSpec.Soundness.ScalarArgs
import MojoSpec.Soundness.Runs
import MojoSpec.Soundness.ScalarOrder
import MojoSpec.Soundness.ScalarBind
import MojoSpec.Soundness.ScalarCallValue
import MojoSpec.Soundness.ScalarPrintValue
import MojoSpec.Soundness.ScalarLen
import MojoSpec.Soundness.ListLen
import MojoSpec.Soundness.ListIndex
import MojoSpec.Soundness.ScalarEval
import MojoSpec.Soundness.CheckerReads
import MojoSpec.Soundness.ScalarMutCheck
import MojoSpec.Soundness.ScalarArgCheck
import MojoSpec.Soundness.ScalarCallOperand
import MojoSpec.Soundness.ScalarPrintOperand
import MojoSpec.Soundness.ListLenCheck
import MojoSpec.Soundness.ListIndexCheck
import MojoSpec.Soundness.ScalarCheckOperand
import MojoSpec.Soundness.ScalarUnaryCheck
import MojoSpec.Soundness.Source
import MojoSpec.Soundness.Execution
import MojoSpec.Soundness.CallFrame
import MojoSpec.Soundness.ValuePart
import MojoSpec.Soundness.DestroyPart
import MojoSpec.Soundness.Destructor
import MojoSpec.Soundness.ScalarFrame
import MojoSpec.Soundness.ScalarStore
import MojoSpec.Soundness.ScalarBinaryOperands
import MojoSpec.Soundness.ScalarCheckExpr
import MojoSpec.Soundness.ScalarLocals
import MojoSpec.Soundness.ScalarPrint
import MojoSpec.Soundness.ListLiteral
import MojoSpec.Soundness.ScalarCleanup
import MojoSpec.Soundness.ScalarStmtExpr
import MojoSpec.Soundness.ScalarWeaker
import MojoSpec.Soundness.ScalarJoin
import MojoSpec.Soundness.ScalarScope
import MojoSpec.Soundness.ScalarControl
import MojoSpec.Soundness.ScalarCall
import MojoSpec.Soundness.ScalarReturn
import MojoSpec.Soundness.ScalarDeclCheck
import MojoSpec.Soundness.ListDeclCheck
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
import MojoSpec.Soundness.ScalarCallCheck
import MojoSpec.Soundness.ScalarReturnCheck
import MojoSpec.Soundness.ScalarWhileCheck
import MojoSpec.Soundness.CheckFunctions
import MojoSpec.Soundness.ScalarEntry
import MojoSpec.Soundness.RunMain
import MojoSpec.Soundness.ScalarBlockCheck
import MojoSpec.Soundness.ScalarFunctions
import MojoSpec.Soundness.ScalarMain
import MojoSpec.Soundness.ListUseGrammar
import MojoSpec.Soundness.StructOperands
import MojoSpec.Soundness.StructFragment
import MojoSpec.Soundness.StructFunctions
import MojoSpec.Soundness.StructValue
import MojoSpec.Soundness.StructConstruct
import MojoSpec.Soundness.StructRead
import MojoSpec.Soundness.StructReadCheck
import MojoSpec.Soundness.StructGrammar
import MojoSpec.Soundness.StructElab
import MojoSpec.Soundness.StructCall
import MojoSpec.Soundness.StructArgs
import MojoSpec.Soundness.StructEval
import MojoSpec.Soundness.StructArgCheck
import MojoSpec.Soundness.StructArgument
import MojoSpec.Soundness.StructCallCheck
import MojoSpec.Soundness.StructOperands
import MojoSpec.Soundness.ListValueElab
import MojoSpec.Soundness.ListStore
import MojoSpec.Soundness.ListMethodFrame
import MojoSpec.Soundness.ListMethodRun
import MojoSpec.Soundness.ListElementWrite
import MojoSpec.Soundness.ListElementWriteCheck
import MojoSpec.Soundness.ListMethodCheck
import MojoSpec.Soundness.ListMethodStmt
import MojoSpec.Soundness.ListAssign

open Verso.Genre Manual
open MojoSpecSite

/-!
The chapter on soundness. It imports and includes the section of each
module under `MojoGrimoire.Soundness`, in reading order, so that a new
section changes only this chapter (#525).
-/

#doc (Manual) "Soundness" =>

Soundness states what validation guarantees about execution: a run of a
valid program never gets stuck. It ends, runs out of steps, or stops with
one of the errors that execution defines. The statement is made for one
fragment of the language at a time, and so far it is proved for the
fragments below.

{includeReadable "." MojoGrimoire.Soundness.Statement "The statement" MojoSpec.Soundness.Statement (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListFragment "The fragment of list locals" MojoSpec.Soundness.ListFragment (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListFragmentV2 "Reading and changing the elements of a list local" MojoSpec.Soundness.ListFragmentV2 (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Frame "Store slots" MojoSpec.Soundness.Frame (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarOperators "Scalar operators" MojoSpec.Soundness.ScalarOperators (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarProgram "Functions of the fragment" MojoSpec.Soundness.ScalarProgram (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarElab "Destruction in scalar expressions" MojoSpec.Soundness.ScalarElab (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListElab "Destruction and list locals" MojoSpec.Soundness.ListElab (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListIndexElab "Destruction and elements of a list" MojoSpec.Soundness.ListIndexElab (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarRead "Scalar reads" MojoSpec.Soundness.ScalarRead (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheck "Validity of scalar variable reads" MojoSpec.Soundness.ScalarCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarTyping "Scalar expression types" MojoSpec.Soundness.ScalarTyping (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ReadOnly "Read-only evaluation" MojoSpec.Soundness.ReadOnly (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarOperand "Scalar operands and delayed reads" MojoSpec.Soundness.ScalarOperand (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefPlaces "The references that places locate" MojoSpec.Soundness.RefPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefOrigins "References point into their origins" MojoSpec.Soundness.RefOrigins (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RefScope "References when a scope ends" MojoSpec.Soundness.RefScope (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListValue "Values of list locals" MojoSpec.Soundness.ListValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.LoadFirst "Reading the operands of an operation" MojoSpec.Soundness.LoadFirst (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarArgs "Evaluating the arguments of a call" MojoSpec.Soundness.ScalarArgs (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Runs "Runs and the machine they leave" MojoSpec.Soundness.Runs (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarOrder "The order of evaluation" MojoSpec.Soundness.ScalarOrder (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarBind "Binding the parameters of a call" MojoSpec.Soundness.ScalarBind (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCallValue "Evaluating a call" MojoSpec.Soundness.ScalarCallValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrintValue "Evaluating print used as a value" MojoSpec.Soundness.ScalarPrintValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarLen "The standard library's `len`" MojoSpec.Soundness.ScalarLen (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListLen "The standard library's `len` of a list" MojoSpec.Soundness.ListLen (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListIndex "Locating an element of a list" MojoSpec.Soundness.ListIndex (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarEval "Preservation of scalar expression types" MojoSpec.Soundness.ScalarEval (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.CheckerReads "Validation that preserves local bindings" MojoSpec.Soundness.CheckerReads (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarMutCheck "Validating the `mut` arguments of a call" MojoSpec.Soundness.ScalarMutCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarArgCheck "Validating the arguments of a call" MojoSpec.Soundness.ScalarArgCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCallOperand "Validating a call inside an expression" MojoSpec.Soundness.ScalarCallOperand (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrintOperand "Validating print used as a value" MojoSpec.Soundness.ScalarPrintOperand (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListLenCheck "Validating `len` of a list" MojoSpec.Soundness.ListLenCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListIndexCheck "Validating an element of a list" MojoSpec.Soundness.ListIndexCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckOperand "Types and uses of scalar operands" MojoSpec.Soundness.ScalarCheckOperand (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarUnaryCheck "Variable reads and unary operator types" MojoSpec.Soundness.ScalarUnaryCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Source "Soundness of accepted source programs" MojoSpec.Soundness.Source (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Execution "Stateful execution at every budget" MojoSpec.Soundness.Execution (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.CallFrame "Calls and the cells of the caller" MojoSpec.Soundness.CallFrame (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ValuePart "The parts of a value" MojoSpec.Soundness.ValuePart (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.DestroyPart "Destroying places" MojoSpec.Soundness.DestroyPart (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.Destructor "Running destructors" MojoSpec.Soundness.Destructor (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarFrame "Scalar local frames" MojoSpec.Soundness.ScalarFrame (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStore "Assignments to scalar storage" MojoSpec.Soundness.ScalarStore (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarBinaryOperands "Binary operands and delayed variable reads" MojoSpec.Soundness.ScalarBinaryOperands (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckExpr "Types of scalar expressions" MojoSpec.Soundness.ScalarCheckExpr (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarLocals "Executing local declarations and assignments" MojoSpec.Soundness.ScalarLocals (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrint "Printing scalar arguments" MojoSpec.Soundness.ScalarPrint (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListLiteral "List literals" MojoSpec.Soundness.ListLiteral (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCleanup "Function-exit cleanup of scalar locals" MojoSpec.Soundness.ScalarCleanup (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStmtExpr "Scalar expressions in statements" MojoSpec.Soundness.ScalarStmtExpr (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWeaker "Weakening scalar initialization facts" MojoSpec.Soundness.ScalarWeaker (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarJoin "Initialization after scalar control-flow joins" MojoSpec.Soundness.ScalarJoin (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarScope "Execution of scalar blocks" MojoSpec.Soundness.ScalarScope (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarControl "Execution of scalar branches and loops" MojoSpec.Soundness.ScalarControl (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCall "Executing an expression statement" MojoSpec.Soundness.ScalarCall (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarReturn "Executing a return" MojoSpec.Soundness.ScalarReturn (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarDeclCheck "Checking scalar declarations" MojoSpec.Soundness.ScalarDeclCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListDeclCheck "Validating a list declaration" MojoSpec.Soundness.ListDeclCheck (level := 1)}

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

{includeReadable "." MojoGrimoire.Soundness.ScalarCallCheck "Validating an expression statement" MojoSpec.Soundness.ScalarCallCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarReturnCheck "Validating a return" MojoSpec.Soundness.ScalarReturnCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWhileCheck "Checking scalar while loops" MojoSpec.Soundness.ScalarWhileCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.CheckFunctions "Checking every function" MojoSpec.Soundness.CheckFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarEntry "Source programs of the fragment" MojoSpec.Soundness.ScalarEntry (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.RunMain "Calling a function and running main" MojoSpec.Soundness.RunMain (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarBlockCheck "Checking scalar blocks and nested scopes" MojoSpec.Soundness.ScalarBlockCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarFunctions "Soundness for programs of functions with struct parameters" MojoSpec.Soundness.ScalarFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListUseGrammar "List names in scalar expressions" MojoSpec.Soundness.ListUseGrammar (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructOperands "Scalar operands, fields, and struct constructions" MojoSpec.Soundness.StructOperands (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructFragment "The fragment of functions with struct parameters" MojoSpec.Soundness.StructFragment (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructFunctions "Soundness of read-only struct parameters" MojoSpec.Soundness.StructFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructValue "Whole values of structs" MojoSpec.Soundness.StructValue (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructConstruct "Building a struct from its fields" MojoSpec.Soundness.StructConstruct (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructRead "Reading the fields of a struct" MojoSpec.Soundness.StructRead (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructReadCheck "Validating a read of a field" MojoSpec.Soundness.StructReadCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructGrammar "Field reads by their parts" MojoSpec.Soundness.StructGrammar (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructElab "Field reads and constructions keep their form" MojoSpec.Soundness.StructElab (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructCall "The temporaries of a call" MojoSpec.Soundness.StructCall (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructArgs "Passing a construction to a struct parameter" MojoSpec.Soundness.StructArgs (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructEval "Running field reads and constructions" MojoSpec.Soundness.StructEval (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructArgCheck "Validating a field read" MojoSpec.Soundness.StructArgCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructArgument "Validating an argument by its form" MojoSpec.Soundness.StructArgument (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructCallCheck "Validating a call once its callee is found" MojoSpec.Soundness.StructCallCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ScalarMain "Soundness for integer and Boolean programs" MojoSpec.Soundness.ScalarMain (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.StructOperands "Scalar operands, fields, and struct constructions" MojoSpec.Soundness.StructOperands (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListValueElab "List values and explicit destruction" MojoSpec.Soundness.ListValueElab (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListStore "Changes to a scalar list cell" MojoSpec.Soundness.ListStore (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListMethodFrame "Evaluating the receiver and arguments of a list method" MojoSpec.Soundness.ListMethodFrame (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListMethodRun "Results of list changes" MojoSpec.Soundness.ListMethodRun (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListElementWrite "The order of an element assignment" MojoSpec.Soundness.ListElementWrite (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListElementWriteCheck "Validating a scalar list element assignment" MojoSpec.Soundness.ListElementWriteCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListMethodCheck "Types of scalar list methods" MojoSpec.Soundness.ListMethodCheck (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListMethodStmt "Declaring and changing list locals" MojoSpec.Soundness.ListMethodStmt (level := 1)}

{includeReadable "." MojoGrimoire.Soundness.ListAssign "Assigning a list or a popped element" MojoSpec.Soundness.ListAssign (level := 1)}
