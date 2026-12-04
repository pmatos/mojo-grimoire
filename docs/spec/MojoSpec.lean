import VersoManual
import MojoGrimoire
import MojoSpecSite.ReadableElab
import MojoSpec.ReadableDocs
import MojoSpec.Chapters.Gaps
import MojoSpec.Chapters.CompilerBugs
import MojoSpec.Chapters.Validity
import MojoSpec.Chapters.Errors
import MojoSpec.Chapters.Behaviour

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

#doc (Manual) "The Mojo specification" =>

Mojo is a programming language in the Python family for systems and
accelerator programming. This document specifies a subset of Mojo: structs
and their methods, the argument conventions, ownership, moves, copies and
references, the destruction of values, control flow, `Int`, `Bool`, lists
and arrays. It says which programs of the subset are valid, which error an
invalid program reports, and what a valid program does when it runs.

Mojo has no written specification of its own. This specification was
extracted from the open-source Mojo compiler at one version, the reference
version, nightly 1.3.0.dev2026111905, which served as its oracle: it
describes Mojo as that compiler implements it.

The specification is formal. Its definitions are written in Lean 4, and
each section shows each definition as a readable block: what it says, in
words and in mathematical notation, in the style of the WebAssembly
specification. The Lean, with its statements and proofs, is hidden under
each block and opens with a click. The Lean definitions are normative:
where a block and its Lean seem to disagree, the Lean is right.

Readable blocks use the notation of the WebAssembly specification.
$`A ::= B \mid C` gives the alternatives of $`A`, one per row of a grammar
box. $`A^?` is an optional $`A`, and $`A^*` a possibly empty sequence of
$`A`. $`\epsilon` is the empty sequence, and $`|s|` the length of the
sequence $`s`.

The chapters follow the life of a program. Structure gives the syntax of
programs. What a program leaves implicit fills in the types and calls that
a program does not write out. Validation decides which programs are valid,
and which error an invalid one reports. Destruction of values says where a
valid program destroys each value, and execution says what it does when it
runs. Soundness states what validation guarantees about execution.

# The reference version

The reference version is the version of Mojo that this specification
describes.

{includeReadable "." MojoGrimoire.Reference "Versions of Mojo" MojoSpec.Reference (level := 2)}

# Structure

A program is a sequence of declarations of functions and structs. This
chapter gives its lexical structure, its abstract syntax, and the concrete
syntax in which a program is written.

{includeReadable "." MojoGrimoire.Parse.Lexer "Lexical structure" MojoSpec.Parse.Lexer (level := 2)}

{includeReadable "." MojoGrimoire.Core.Types "Names, types, conventions and operators" MojoSpec.Core.Types (level := 2)}

{includeReadable "." MojoGrimoire.Core.Syntax "Places, expressions and statements" MojoSpec.Core.Syntax (level := 2)}

{includeReadable "." MojoGrimoire.Core.Program "Functions, structs and programs" MojoSpec.Core.Program (level := 2)}

{includeReadable "." MojoGrimoire.Core.Source "Source syntax and explicit ownership" MojoSpec.Core.Source (level := 2)}

{includeReadable "." MojoGrimoire.Core.Equality "Equality of terms" MojoSpec.Core.Equality (level := 2)}

{includeReadable "." MojoGrimoire.Parse.Parser "Names, keywords and types" MojoSpec.Parse.Parser (level := 2)}

{includeReadable "." MojoGrimoire.Parse.Expr "The syntax of expressions" MojoSpec.Parse.Expr (level := 2)}

{includeReadable "." MojoGrimoire.Parse.Stmt "The syntax of statements and declarations" MojoSpec.Parse.Stmt (level := 2)}

{includeReadable "." MojoGrimoire.Parse.Subset "What the subset leaves out" MojoSpec.Parse.Subset (level := 2)}

# What a program leaves implicit

A program leaves some things implicit: the type of a variable declared
without one, the type of a literal, the struct that `Self` names, and the
method that an operator on a struct calls. This chapter makes them
explicit, so that the later chapters see only programs that write them out.

{includeReadable "." MojoGrimoire.Parse.SelfType "Self in methods" MojoSpec.Parse.SelfType (level := 2)}

{includeReadable "." MojoGrimoire.Parse.Dispatch "Operators on structs" MojoSpec.Parse.Dispatch (level := 2)}

{includeReadable "." MojoGrimoire.Parse.HiddenTypes "Types that a variable hides" MojoSpec.Parse.HiddenTypes (level := 2)}

{includeReadable "." MojoGrimoire.Parse.Compared "Expected types of literals" MojoSpec.Parse.Compared (level := 2)}

{includeReadable "." MojoGrimoire.Parse.InferExpr "Type inference in expressions" MojoSpec.Parse.InferExpr (level := 2)}

{includeReadable "." MojoGrimoire.Parse.Infer "Type inference" MojoSpec.Parse.Infer (level := 2)}

# Validation

Validation decides which programs are valid. It checks types, the argument
conventions and ownership. An invalid program is rejected with a class of
error; when a program has several errors, the rules below say which one it
reports.

{includeReadable "." MojoGrimoire.Check.Errors "Errors" MojoSpec.Check.Errors (level := 2)}

{includeReadable "." MojoGrimoire.Check.Env "The program's tables" MojoSpec.Check.Env (level := 2)}

{includeReadable "." MojoGrimoire.Check.State "The context of validation" MojoSpec.Check.State (level := 2)}

{includeReadable "." MojoGrimoire.Check.Loc "Located operands" MojoSpec.Check.Loc (level := 2)}

{includeReadable "." MojoGrimoire.Check.Fit "Arguments that do not fit" MojoSpec.Check.Fit (level := 2)}

{includeReadable "." MojoGrimoire.Check.Change "Changes and late re-checks" MojoSpec.Check.Change (level := 2)}

{includeReadable "." MojoGrimoire.Check.Transfer "Reading and transferring" MojoSpec.Check.Transfer (level := 2)}

{includeReadable "." MojoGrimoire.Check.Pass "Passing arguments" MojoSpec.Check.Pass (level := 2)}

{includeReadable "." MojoGrimoire.Check.Operators "Operators" MojoSpec.Check.Operators (level := 2)}

{includeReadable "." MojoGrimoire.Check.Methods "Methods" MojoSpec.Check.Methods (level := 2)}

{includeReadable "." MojoGrimoire.Check.Folded "Constant tests" MojoSpec.Check.Folded (level := 2)}

{includeReadable "." MojoGrimoire.Check.Compare "Comparisons" MojoSpec.Check.Compare (level := 2)}

{includeReadable "." MojoGrimoire.Check.Logic "The test of a struct operand" MojoSpec.Check.Logic (level := 2)}

{includeReadable "." MojoGrimoire.Check.Ownership "Checking explicit ownership" MojoSpec.Check.Ownership (level := 2)}

{includeReadable "." MojoGrimoire.Check.Binary "Binary operations" MojoSpec.Check.Binary (level := 2)}

{includeReadable "." MojoGrimoire.Check.Elems "Elements of literals" MojoSpec.Check.Elems (level := 2)}

{includeReadable "." MojoGrimoire.Check.Range "The arguments of range" MojoSpec.Check.Range (level := 2)}

{includeReadable "." MojoGrimoire.Check.Expr "Expressions and arguments" MojoSpec.Check.Expr (level := 2)}

{includeReadable "." MojoGrimoire.Check.Ref "References" MojoSpec.Check.Ref (level := 2)}

{includeReadable "." MojoGrimoire.Check.Subscript "Assigning a subscript of a struct" MojoSpec.Check.Subscript (level := 2)}

{includeReadable "." MojoGrimoire.Check.Exit "Ends, exits, joins and loops" MojoSpec.Check.Exit (level := 2)}

{includeReadable "." MojoGrimoire.Check.Stmt "Statements" MojoSpec.Check.Stmt (level := 2)}

{includeReadable "." MojoGrimoire.Check.Block "Blocks" MojoSpec.Check.Block (level := 2)}

{includeReadable "." MojoGrimoire.Check.Resolve "Resolution before a signature" MojoSpec.Check.Resolve (level := 2)}

{includeReadable "." MojoGrimoire.Check.Program "Programs" MojoSpec.Check.Program (level := 2)}

{includeReadable "." MojoGrimoire.Check.Instantiate "Instantiation" MojoSpec.Check.Instantiate (level := 2)}

{includeReadable "." MojoGrimoire.Check.Elaboration "Checking source and explicit code" MojoSpec.Check.Elaboration (level := 2)}

{includeReadable "." MojoGrimoire.Check.ElaborationDecl "Declarations after elaboration" MojoSpec.Check.ElaborationDecl (level := 2)}
{includeReadable "." MojoGrimoire.Check.ElaborationFold "Constant conditions after elaboration" MojoSpec.Check.ElaborationFold (level := 2)}

{includeReadable "." MojoGrimoire.Check.ElaborationIndex "Calls in indices after elaboration" MojoSpec.Check.ElaborationIndex (level := 2)}

{includeReadable "." MojoGrimoire.Check.ElaborationStorage "Storage checks after elaboration" MojoSpec.Check.ElaborationStorage (level := 2)}

{includeReadable "." MojoGrimoire.Check.ElaborationBodies "Corresponding declarations" MojoSpec.Check.ElaborationBodies (level := 2)}

{includeReadable "." MojoGrimoire.Check.ElaborationTypes "Type validity and missing returns" MojoSpec.Check.ElaborationTypes (level := 2)}

{includeReadable "." MojoGrimoire.Check.ElaborationFlow "Ownership validity in declaration order" MojoSpec.Check.ElaborationFlow (level := 2)}

{includeReadable "." MojoGrimoire.Check.ElaborationFoldedBodies "Validation of folded conditions" MojoSpec.Check.ElaborationFoldedBodies (level := 2)}

{includeReadable "." MojoGrimoire.Check.ElaborationValidation "From valid bodies to a valid explicit program" MojoSpec.Check.ElaborationValidation (level := 2)}

# Destruction of values

Mojo destroys each value as soon as possible, right after its last use.
This chapter says where that is. It makes each point of destruction
explicit as a `drop` of the value, so that execution destroys only what a
`drop` names and what remains when a function returns.

{includeReadable "." MojoGrimoire.Elab.Live "Uses, moves and liveness" MojoSpec.Elab.Live (level := 2)}

{includeReadable "." MojoGrimoire.Elab.Origins "The origins of references" MojoSpec.Elab.Origins (level := 2)}

{includeReadable "." MojoGrimoire.Elab.Temps "Temporaries of returned references" MojoSpec.Elab.Temps (level := 2)}

{includeReadable "." MojoGrimoire.Elab.Late "Subscripts read late" MojoSpec.Elab.Late (level := 2)}

{includeReadable "." MojoGrimoire.Elab.Operands "What an operation destroys" MojoSpec.Elab.Operands (level := 2)}

{includeReadable "." MojoGrimoire.Elab.Operations "Destruction in operations" MojoSpec.Elab.Operations (level := 2)}

{includeReadable "." MojoGrimoire.Elab.Elaborate "Points of destruction" MojoSpec.Elab.Elaborate (level := 2)}

{includeReadable "." MojoGrimoire.Elab.Strip "Destruction adds only drops" MojoSpec.Elab.Strip (level := 2)}

{includeReadable "." MojoGrimoire.Elab.Source "Making ownership explicit in source programs" MojoSpec.Elab.Source (level := 2)}

# Execution

Execution runs a valid program, with its points of destruction made
explicit, step by step: what it prints, and how the run ends.

{includeReadable "." MojoGrimoire.Interp.Value "Values" MojoSpec.Interp.Value (level := 2)}

{includeReadable "." MojoGrimoire.Interp.Machine "Runtime structure" MojoSpec.Interp.Machine (level := 2)}

{includeReadable "." MojoGrimoire.Interp.Args "Arguments and operands" MojoSpec.Interp.Args (level := 2)}

{includeReadable "." MojoGrimoire.Interp.Eval "Evaluation" MojoSpec.Interp.Eval (level := 2)}

{includeReadable "." MojoGrimoire.Interp.Run "Running a program" MojoSpec.Interp.Run (level := 2)}

# Soundness

Soundness states what validation guarantees about execution: a run of a
valid program never gets stuck. It ends, runs out of steps, or stops with
one of the errors that execution defines. The statement is made for one
fragment of the language at a time, and so far it is proved for the
fragments below.

{includeReadable "." MojoGrimoire.Soundness.Statement "The statement" MojoSpec.Soundness.Statement (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.Frame "Validation and the store" MojoSpec.Soundness.Frame (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarOperators "Scalar operators" MojoSpec.Soundness.ScalarOperators (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarElab "Destruction in scalar programs" MojoSpec.Soundness.ScalarElab (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarRead "Scalar reads" MojoSpec.Soundness.ScalarRead (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheck "Validity of scalar variable reads" MojoSpec.Soundness.ScalarCheck (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarTyping "Scalar expression types" MojoSpec.Soundness.ScalarTyping (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ReadOnly "Read-only evaluation" MojoSpec.Soundness.ReadOnly (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarOperand "Scalar operands and delayed reads" MojoSpec.Soundness.ScalarOperand (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarLogic "Short-circuit evaluation on scalars" MojoSpec.Soundness.ScalarLogic (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarEval "Preservation of scalar expression types" MojoSpec.Soundness.ScalarEval (level := 2)}
{includeReadable "." MojoGrimoire.Soundness.CheckerReads "Validation that preserves local bindings" MojoSpec.Soundness.CheckerReads (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckOperand "Types and uses of scalar operands" MojoSpec.Soundness.ScalarCheckOperand (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarUnaryCheck "Variable reads and unary operator types" MojoSpec.Soundness.ScalarUnaryCheck (level := 2)}
{includeReadable "." MojoGrimoire.Soundness.Source "Soundness of accepted source programs" MojoSpec.Soundness.Source (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.Execution "Stateful execution at every budget" MojoSpec.Soundness.Execution (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarFrame "Scalar local frames" MojoSpec.Soundness.ScalarFrame (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStore "Assignments to scalar storage" MojoSpec.Soundness.ScalarStore (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarBinaryOperands "Binary operands and delayed variable reads" MojoSpec.Soundness.ScalarBinaryOperands (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckExpr "Types of scalar expressions" MojoSpec.Soundness.ScalarCheckExpr (level := 2)}
{includeReadable "." MojoGrimoire.Soundness.ScalarLocals "Executing local declarations and assignments" MojoSpec.Soundness.ScalarLocals (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrint "Printing scalar arguments" MojoSpec.Soundness.ScalarPrint (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCleanup "Function-exit cleanup of scalar locals" MojoSpec.Soundness.ScalarCleanup (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStmtExpr "Scalar expressions in statements" MojoSpec.Soundness.ScalarStmtExpr (level := 2)}
{includeReadable "." MojoGrimoire.Soundness.ScalarWeaker "Weakening scalar initialization facts" MojoSpec.Soundness.ScalarWeaker (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarJoin "Initialization after scalar control-flow joins" MojoSpec.Soundness.ScalarJoin (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarScope "Execution of scalar blocks" MojoSpec.Soundness.ScalarScope (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarControl "Execution of scalar branches and loops" MojoSpec.Soundness.ScalarControl (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.CheckerReads "Validation that preserves local bindings" MojoSpec.Soundness.CheckerReads (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckOperand "Types and uses of scalar operands" MojoSpec.Soundness.ScalarCheckOperand (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarUnaryCheck "Variable reads and unary operator types" MojoSpec.Soundness.ScalarUnaryCheck (level := 2)}
{includeReadable "." MojoGrimoire.Soundness.Source "Soundness of accepted source programs" MojoSpec.Soundness.Source (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.Execution "Stateful execution at every budget" MojoSpec.Soundness.Execution (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarFrame "Scalar local frames" MojoSpec.Soundness.ScalarFrame (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStore "Assignments to scalar storage" MojoSpec.Soundness.ScalarStore (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarBinaryOperands "Binary operands and delayed variable reads" MojoSpec.Soundness.ScalarBinaryOperands (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckExpr "Types of scalar expressions" MojoSpec.Soundness.ScalarCheckExpr (level := 2)}
{includeReadable "." MojoGrimoire.Soundness.ScalarLocals "Executing local declarations and assignments" MojoSpec.Soundness.ScalarLocals (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrint "Printing scalar arguments" MojoSpec.Soundness.ScalarPrint (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCleanup "Function-exit cleanup of scalar locals" MojoSpec.Soundness.ScalarCleanup (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStmtExpr "Scalar expressions in statements" MojoSpec.Soundness.ScalarStmtExpr (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarDeclCheck "Checking scalar declarations" MojoSpec.Soundness.ScalarDeclCheck (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarPrintCheck "Checking the arguments of print" MojoSpec.Soundness.ScalarPrintCheck (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWrites "Assignments to outer scalar locals" MojoSpec.Soundness.ScalarWrites (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWritesJoin "Effects of branches and repeated loop checks" MojoSpec.Soundness.ScalarWritesJoin (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarLoopCheck "Checking scalar loop backedges" MojoSpec.Soundness.ScalarLoopCheck (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarCheckState "Source names in scalar frames" MojoSpec.Soundness.ScalarCheckState (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarScopeCheck "Checking scalar scope exits" MojoSpec.Soundness.ScalarScopeCheck (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarStateEq "Equality of scalar loop-head states" MojoSpec.Soundness.ScalarStateEq (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWriteEffect "Filling an owned scalar cell" MojoSpec.Soundness.ScalarWriteEffect (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarAssignCheck "Checking a whole scalar assignment" MojoSpec.Soundness.ScalarAssignCheck (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarControlEffect "Executing joined branches and loop heads" MojoSpec.Soundness.ScalarControlEffect (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarSimple "Checking and executing simple scalar statements" MojoSpec.Soundness.ScalarSimple (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarWhileCheck "Checking scalar while loops" MojoSpec.Soundness.ScalarWhileCheck (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.CheckMain "Checking the entry point" MojoSpec.Soundness.CheckMain (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.ScalarEntry "Scalar source programs" MojoSpec.Soundness.ScalarEntry (level := 2)}

{includeReadable "." MojoGrimoire.Soundness.RunMain "Running main and its final cleanup" MojoSpec.Soundness.RunMain (level := 2)}

# Appendix A: Gaps and divergences
%%%
tag := "gaps-and-divergences"
file := "gaps-and-divergences"
number := false
%%%

This appendix says where the specification and the Mojo compiler at the
reference version part ways. A known gap is a part of Mojo that the
specification does not define yet. A known divergence is a part that it
defines, where it differs from the compiler today: either the compiler has
a bug, and the specification does what the fixed compiler does, or the
specification is wrong, and a tracked issue will bring it in line with the
compiler. Each entry gives an example program.

Outside this appendix and the reference version, the specification does
not speak of the compiler.

{include 2 MojoSpec.Chapters.Gaps}

{include 2 MojoSpec.Chapters.CompilerBugs}

{include 2 MojoSpec.Chapters.Validity}

{include 2 MojoSpec.Chapters.Errors}

{include 2 MojoSpec.Chapters.Behaviour}
