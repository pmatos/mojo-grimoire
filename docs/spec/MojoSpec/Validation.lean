import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Check.Errors
import MojoSpec.Check.SignatureForm
import MojoSpec.Check.MethodSignature
import MojoSpec.Check.RangeMethods
import MojoSpec.Check.ViewMethods
import MojoSpec.Check.PointerConvert
import MojoSpec.Check.PointerTypes
import MojoSpec.Check.PointerMethods
import MojoSpec.Check.TextOps
import MojoSpec.Check.TextViewOps
import MojoSpec.Check.TextPieces
import MojoSpec.Check.TextIters
import MojoSpec.Check.TextGather
import MojoSpec.Check.CodepointMembers
import MojoSpec.Check.TextArgCode
import MojoSpec.Check.SpanMembers
import MojoSpec.Check.String
import MojoSpec.Check.TypeNames
import MojoSpec.Check.BitCopies
import MojoSpec.Check.LibraryNames
import MojoSpec.Check.IntInPlace
import MojoSpec.Check.HashCalls
import MojoSpec.Check.NumberCalls
import MojoSpec.Check.InputCalls
import MojoSpec.Check.ForeignTexts
import MojoSpec.Check.TableCalls
import MojoSpec.Check.SystemCalls
import MojoSpec.Check.Members
import MojoSpec.Check.Builtins
import MojoSpec.Check.Env
import MojoSpec.Check.LateGetters
import MojoSpec.Check.ErrorTypes
import MojoSpec.Check.PointerPlaces
import MojoSpec.Check.Cycles
import MojoSpec.Check.PreludeNames
import MojoSpec.Check.NamedValues
import MojoSpec.Check.PreludeAttributes
import MojoSpec.Check.ArrayMembers
import MojoSpec.Check.ByteLength
import MojoSpec.Check.GenericIndex
import MojoSpec.Check.Phase
import MojoSpec.Check.State
import MojoSpec.Check.Places
import MojoSpec.Check.PointerValid
import MojoSpec.Check.PointerUse
import MojoSpec.Check.PassedLoc
import MojoSpec.Check.Loc
import MojoSpec.Check.SharedOrigin
import MojoSpec.Check.GenericLocs
import MojoSpec.Check.OwnedOrigin
import MojoSpec.Check.Fit
import MojoSpec.Check.LiteralFit
import MojoSpec.Check.Change
import MojoSpec.Check.ConstantOperand
import MojoSpec.Check.Transfer
import MojoSpec.Check.InstCalls
import MojoSpec.Check.Pass
import MojoSpec.Check.ArgOrder
import MojoSpec.Check.OperandTy
import MojoSpec.Check.FunValue
import MojoSpec.Check.SetterIndex
import MojoSpec.Check.OperatorNames
import MojoSpec.Check.Operators
import MojoSpec.Check.VectorCalls
import MojoSpec.Check.Overloads
import MojoSpec.Check.FreeFunctions
import MojoSpec.Check.StructResolution
import MojoSpec.Check.Signature
import MojoSpec.Check.SliceMisfit
import MojoSpec.Check.Methods
import MojoSpec.Check.NoCopy
import MojoSpec.Check.FnTypes
import MojoSpec.Check.ValueCall
import MojoSpec.Check.ForeignKinds
import MojoSpec.Check.LibraryForeign
import MojoSpec.Check.Params
import MojoSpec.Check.Shape
import MojoSpec.Check.Decorators
import MojoSpec.Check.Evaluated
import MojoSpec.Parse.UnfitBody
import MojoSpec.Check.Inlining
import MojoSpec.Check.Folded
import MojoSpec.Check.Compare
import MojoSpec.Check.Logic
import MojoSpec.Check.LoadOrder
import MojoSpec.Check.ArgLoad
import MojoSpec.Check.Steps
import MojoSpec.Check.Operation
import MojoSpec.Check.Ownership
import MojoSpec.Check.BoolCompare
import MojoSpec.Check.Unary
import MojoSpec.Check.Binary
import MojoSpec.Check.Elems
import MojoSpec.Check.Range
import MojoSpec.Check.ListInit
import MojoSpec.Check.LiteralConvert
import MojoSpec.Check.RefCall
import MojoSpec.Check.Expr
import MojoSpec.Check.CallArms
import MojoSpec.Check.PrintDrops
import MojoSpec.Check.Invocation
import MojoSpec.Check.Ref
import MojoSpec.Check.ViewAccess
import MojoSpec.Check.Subscript
import MojoSpec.Check.Reach
import MojoSpec.Check.Exit
import MojoSpec.Check.ErrorEdge
import MojoSpec.Check.Cleanup
import MojoSpec.Check.Target
import MojoSpec.Check.LocationProbe
import MojoSpec.Check.CallPlan
import MojoSpec.Check.Constructed
import MojoSpec.Check.ShownSteps
import MojoSpec.Check.Values
import MojoSpec.Check.Stmt
import MojoSpec.Check.StmtEquations
import MojoSpec.Check.Block
import MojoSpec.Check.LoopReplay
import MojoSpec.Check.Resolve
import MojoSpec.Check.Declarations
import MojoSpec.Check.TraitDecls
import MojoSpec.Check.Generics
import MojoSpec.Check.PreludeTraits
import MojoSpec.Check.Traits
import MojoSpec.Check.Program
import MojoSpec.Check.TypePhase
import MojoSpec.Check.Need
import MojoSpec.Check.FirstError
import MojoSpec.Check.Rounds
import MojoSpec.Check.SplitParts
import MojoSpec.Check.ReachedBodies
import MojoSpec.Check.Instantiate

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on validation. It imports and includes the section of each
module of its area, in reading order, so that a new section changes only
this chapter (#525).
-/

#doc (Manual) "Validation" =>

Validation decides which programs are valid. It checks types, the argument
conventions and ownership. An invalid program is rejected with a class of
error; when a program has several errors, the rules below say which one it
reports.

{includeReadable "." MojoGrimoire.Check.Errors "Errors" MojoSpec.Check.Errors (level := 1)}

{includeReadable "." MojoGrimoire.Check.SignatureForm "Signatures" MojoSpec.Check.SignatureForm (level := 1)}

{includeReadable "." MojoGrimoire.Check.MethodSignature "The methods of a list and an array" MojoSpec.Check.MethodSignature (level := 1)}

{includeReadable "." MojoGrimoire.Check.RangeMethods "The methods of a range" MojoSpec.Check.RangeMethods (level := 1)}

{includeReadable "." MojoGrimoire.Check.ViewMethods "The methods of a view" MojoSpec.Check.ViewMethods (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerConvert "Conversion of pointers" MojoSpec.Check.PointerConvert (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerTypes "Origins in a signature" MojoSpec.Check.PointerTypes (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerMethods "The methods of a pointer" MojoSpec.Check.PointerMethods (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextOps "Operations that read a text" MojoSpec.Check.TextOps (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextViewOps "Operations that give a view of a text" MojoSpec.Check.TextViewOps (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextPieces "Operations that cut a text" MojoSpec.Check.TextPieces (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextIters "Iterators over a text" MojoSpec.Check.TextIters (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextGather "Lists of views" MojoSpec.Check.TextGather (level := 1)}

{includeReadable "." MojoGrimoire.Check.CodepointMembers "Members of a codepoint" MojoSpec.Check.CodepointMembers (level := 1)}

{includeReadable "." MojoGrimoire.Check.TextArgCode "The arguments of a writer of text" MojoSpec.Check.TextArgCode (level := 1)}

{includeReadable "." MojoGrimoire.Check.SpanMembers "Members of a view of a text" MojoSpec.Check.SpanMembers (level := 1)}

{includeReadable "." MojoGrimoire.Check.String "Signatures of String operations" MojoSpec.Check.String (level := 1)}

{includeReadable "." MojoGrimoire.Check.TypeNames "Names in type annotations" MojoSpec.Check.TypeNames (level := 1)}

{includeReadable "." MojoGrimoire.Check.BitCopies "Copies that copy bits" MojoSpec.Check.BitCopies (level := 1)}

{includeReadable "." MojoGrimoire.Check.IntInPlace "The in-place operators of Int" MojoSpec.Check.IntInPlace (level := 1)}

{includeReadable "." MojoGrimoire.Check.HashCalls "Signatures of the hash operations" MojoSpec.Check.HashCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.SystemCalls "Signatures of the environment and the clock" MojoSpec.Check.SystemCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.NumberCalls "Signatures of the functions of numbers" MojoSpec.Check.NumberCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.InputCalls "Signatures of the calls on files, input and arguments" MojoSpec.Check.InputCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.ForeignTexts "Operations on texts for C" MojoSpec.Check.ForeignTexts (level := 1)}

{includeReadable "." MojoGrimoire.Check.TableCalls "Signatures of the table operations" MojoSpec.Check.TableCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.Members "Functions and members" MojoSpec.Check.Members (level := 1)}

{includeReadable "." MojoGrimoire.Check.LateGetters "Subscripts and attributes read late" MojoSpec.Check.LateGetters (level := 1)}

{includeReadable "." MojoGrimoire.Check.Builtins "Functions of the prelude" MojoSpec.Check.Builtins (level := 1)}

{includeReadable "." MojoGrimoire.Check.Env "The program's tables" MojoSpec.Check.Env (level := 1)}

{includeReadable "." MojoGrimoire.Check.ErrorTypes "The type of a function's errors" MojoSpec.Check.ErrorTypes (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerPlaces "The origin of a place" MojoSpec.Check.PointerPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Check.Cycles "Cycles of fields" MojoSpec.Check.Cycles (level := 1)}

{includeReadable "." MojoGrimoire.Check.PreludeNames "Names of the prelude" MojoSpec.Check.PreludeNames (level := 1)}

{includeReadable "." MojoGrimoire.Check.NamedValues "Names that are no variables" MojoSpec.Check.NamedValues (level := 1)}

{includeReadable "." MojoGrimoire.Check.PreludeAttributes "Attributes of the type List" MojoSpec.Check.PreludeAttributes (level := 1)}

{includeReadable "." MojoGrimoire.Check.ArrayMembers "Names of the members of an array" MojoSpec.Check.ArrayMembers (level := 1)}

{includeReadable "." MojoGrimoire.Check.ByteLength "The bytes of a list's elements" MojoSpec.Check.ByteLength (level := 1)}

{includeReadable "." MojoGrimoire.Check.Phase "The phases of validation" MojoSpec.Check.Phase (level := 1)}

{includeReadable "." MojoGrimoire.Check.State "The context of validation" MojoSpec.Check.State (level := 1)}

{includeReadable "." MojoGrimoire.Check.Places "Variables and places" MojoSpec.Check.Places (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerValid "When a pointer is valid" MojoSpec.Check.PointerValid (level := 1)}

{includeReadable "." MojoGrimoire.Check.PointerUse "Pointers among the variables in scope" MojoSpec.Check.PointerUse (level := 1)}

{includeReadable "." MojoGrimoire.Check.PassedLoc "Argument exclusivity" MojoSpec.Check.PassedLoc (level := 1)}

{includeReadable "." MojoGrimoire.Check.Loc "Located operands" MojoSpec.Check.Loc (level := 1)}

{includeReadable "." MojoGrimoire.Check.SharedOrigin "Parameters with an origin of their own" MojoSpec.Check.SharedOrigin (level := 1)}

{includeReadable "." MojoGrimoire.Check.GenericLocs "Locations passed to a generic parameter" MojoSpec.Check.GenericLocs (level := 1)}

{includeReadable "." MojoGrimoire.Check.GenericIndex "Generic indices" MojoSpec.Check.GenericIndex (level := 1)}

{includeReadable "." MojoGrimoire.Check.OwnedOrigin "A var parameter in an origin" MojoSpec.Check.OwnedOrigin (level := 1)}

{includeReadable "." MojoGrimoire.Check.Fit "Arguments that do not fit" MojoSpec.Check.Fit (level := 1)}

{includeReadable "." MojoGrimoire.Check.LiteralFit "Literals and list sources that fit" MojoSpec.Check.LiteralFit (level := 1)}

{includeReadable "." MojoGrimoire.Check.Change "Changes and late re-checks" MojoSpec.Check.Change (level := 1)}

{includeReadable "." MojoGrimoire.Check.ConstantOperand "Constant operands" MojoSpec.Check.ConstantOperand (level := 1)}

{includeReadable "." MojoGrimoire.Check.Transfer "Reading and transferring" MojoSpec.Check.Transfer (level := 1)}

{includeReadable "." MojoGrimoire.Check.InstCalls "The bodies that a statement runs" MojoSpec.Check.InstCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.Pass "Passing arguments" MojoSpec.Check.Pass (level := 1)}

{includeReadable "." MojoGrimoire.Check.ArgOrder "The order of a call's errors" MojoSpec.Check.ArgOrder (level := 1)}

{includeReadable "." MojoGrimoire.Check.OperandTy "The type of an operand" MojoSpec.Check.OperandTy (level := 1)}

{includeReadable "." MojoGrimoire.Check.FunValue "Functions as values" MojoSpec.Check.FunValue (level := 1)}

{includeReadable "." MojoGrimoire.Check.ForeignKinds "What C functions pass" MojoSpec.Check.ForeignKinds (level := 1)}

{includeReadable "." MojoGrimoire.Check.LibraryForeign "C functions that the library calls" MojoSpec.Check.LibraryForeign (level := 1)}

{includeReadable "." MojoGrimoire.Check.SetterIndex "Indices that a setter changes" MojoSpec.Check.SetterIndex (level := 1)}

{includeReadable "." MojoGrimoire.Check.OperatorNames "The methods of operators" MojoSpec.Check.OperatorNames (level := 1)}

{includeReadable "." MojoGrimoire.Check.Operators "Operators" MojoSpec.Check.Operators (level := 1)}

{includeReadable "." MojoGrimoire.Check.VectorCalls "Operations on vectors" MojoSpec.Check.VectorCalls (level := 1)}

{includeReadable "." MojoGrimoire.Check.Overloads "Overload resolution" MojoSpec.Check.Overloads (level := 1)}

{includeReadable "." MojoGrimoire.Check.FreeFunctions "Free functions in the type phase" MojoSpec.Check.FreeFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Check.Decorators "Decorators" MojoSpec.Check.Decorators (level := 1)}

{includeReadable "." MojoGrimoire.Parse.UnfitBody "Bodies that do not fit their decorators" MojoSpec.Parse.UnfitBody (level := 1)}

{includeReadable "." MojoGrimoire.Check.Evaluated "Functions that Mojo evaluates itself" MojoSpec.Check.Evaluated (level := 1)}

{includeReadable "." MojoGrimoire.Check.StructResolution "Struct declarations" MojoSpec.Check.StructResolution (level := 1)}

{includeReadable "." MojoGrimoire.Check.Signature "Signatures" MojoSpec.Check.Signature (level := 1)}

{includeReadable "." MojoGrimoire.Check.SliceMisfit "Parts that no slice takes" MojoSpec.Check.SliceMisfit (level := 1)}

{includeReadable "." MojoGrimoire.Check.Methods "Methods" MojoSpec.Check.Methods (level := 1)}

{includeReadable "." MojoGrimoire.Check.NoCopy "Copies of no value" MojoSpec.Check.NoCopy (level := 1)}

{includeReadable "." MojoGrimoire.Check.FnTypes "Function types" MojoSpec.Check.FnTypes (level := 1)}

{includeReadable "." MojoGrimoire.Check.ValueCall "Calls of values" MojoSpec.Check.ValueCall (level := 1)}

{includeReadable "." MojoGrimoire.Check.Folded "Constant tests" MojoSpec.Check.Folded (level := 1)}

{includeReadable "." MojoGrimoire.Check.Compare "Comparisons" MojoSpec.Check.Compare (level := 1)}

{includeReadable "." MojoGrimoire.Check.Logic "The test of a struct operand" MojoSpec.Check.Logic (level := 1)}

{includeReadable "." MojoGrimoire.Check.LoadOrder "The order of operand loads" MojoSpec.Check.LoadOrder (level := 1)}

{includeReadable "." MojoGrimoire.Check.ArgLoad "How a call obtains an argument" MojoSpec.Check.ArgLoad (level := 1)}

{includeReadable "." MojoGrimoire.Check.Steps "References that late getters invalidate" MojoSpec.Check.Steps (level := 1)}

{includeReadable "." MojoGrimoire.Check.Operation "Operations" MojoSpec.Check.Operation (level := 1)}

{includeReadable "." MojoGrimoire.Check.Ownership "Checking explicit ownership" MojoSpec.Check.Ownership (level := 1)}

{includeReadable "." MojoGrimoire.Check.BoolCompare "Literals compared with Booleans" MojoSpec.Check.BoolCompare (level := 1)}

{includeReadable "." MojoGrimoire.Check.Unary "Unary operations" MojoSpec.Check.Unary (level := 1)}

{includeReadable "." MojoGrimoire.Check.Binary "Binary operations" MojoSpec.Check.Binary (level := 1)}

{includeReadable "." MojoGrimoire.Check.Elems "Elements of literals" MojoSpec.Check.Elems (level := 1)}

{includeReadable "." MojoGrimoire.Check.Range "The arguments of range" MojoSpec.Check.Range (level := 1)}

{includeReadable "." MojoGrimoire.Check.ListInit "The argument of a new list" MojoSpec.Check.ListInit (level := 1)}

{includeReadable "." MojoGrimoire.Check.LiteralConvert "Literals converted where they stand" MojoSpec.Check.LiteralConvert (level := 1)}

{includeReadable "." MojoGrimoire.Check.RefCall "Calls that supply locations" MojoSpec.Check.RefCall (level := 1)}

{includeReadable "." MojoGrimoire.Check.Expr "Expressions and arguments" MojoSpec.Check.Expr (level := 1)}

{includeReadable "." MojoGrimoire.Check.CallArms "Calls of the standard library and methods" MojoSpec.Check.CallArms (level := 1)}

{includeReadable "." MojoGrimoire.Check.PrintDrops "The drops around a printed literal" MojoSpec.Check.PrintDrops (level := 1)}

{includeReadable "." MojoGrimoire.Check.LibraryNames "Names of the parameters of the library" MojoSpec.Check.LibraryNames (level := 1)}

{includeReadable "." MojoGrimoire.Check.Invocation "Validating a call" MojoSpec.Check.Invocation (level := 1)}

{includeReadable "." MojoGrimoire.Check.Ref "References" MojoSpec.Check.Ref (level := 1)}

{includeReadable "." MojoGrimoire.Check.ViewAccess "Views and the places they show" MojoSpec.Check.ViewAccess (level := 1)}

{includeReadable "." MojoGrimoire.Check.Subscript "Assigning a subscript of a struct" MojoSpec.Check.Subscript (level := 1)}

{includeReadable "." MojoGrimoire.Check.Reach "Literal conditions and reachable paths" MojoSpec.Check.Reach (level := 1)}

{includeReadable "." MojoGrimoire.Check.Exit "Ends, exits, joins and loops" MojoSpec.Check.Exit (level := 1)}

{includeReadable "." MojoGrimoire.Check.ErrorEdge "Edges of errors and returns" MojoSpec.Check.ErrorEdge (level := 1)}

{includeReadable "." MojoGrimoire.Check.Cleanup "Cleanups" MojoSpec.Check.Cleanup (level := 1)}

{includeReadable "." MojoGrimoire.Check.Target "Assignment targets" MojoSpec.Check.Target (level := 1)}

{includeReadable "." MojoGrimoire.Check.LocationProbe "When origins stay the same" MojoSpec.Check.LocationProbe (level := 1)}

{includeReadable "." MojoGrimoire.Check.CallPlan "Origins of nested calls" MojoSpec.Check.CallPlan (level := 1)}

{includeReadable "." MojoGrimoire.Check.Constructed "Building an assigned value in place" MojoSpec.Check.Constructed (level := 1)}

{includeReadable "." MojoGrimoire.Check.ShownSteps "What a view shows" MojoSpec.Check.ShownSteps (level := 1)}

{includeReadable "." MojoGrimoire.Check.Values "Values of statements" MojoSpec.Check.Values (level := 1)}

{includeReadable "." MojoGrimoire.Check.Stmt "Statements" MojoSpec.Check.Stmt (level := 1)}

{includeReadable "." MojoGrimoire.Check.StmtEquations "Statement equations" MojoSpec.Check.StmtEquations (level := 1)}

{includeReadable "." MojoGrimoire.Check.Block "Blocks" MojoSpec.Check.Block (level := 1)}

{includeReadable "." MojoGrimoire.Check.LoopReplay "Repeated visits to a loop body" MojoSpec.Check.LoopReplay (level := 1)}

{includeReadable "." MojoGrimoire.Check.Resolve "Resolution before a signature" MojoSpec.Check.Resolve (level := 1)}

{includeReadable "." MojoGrimoire.Check.Params "Parameters on entry" MojoSpec.Check.Params (level := 1)}

{includeReadable "." MojoGrimoire.Check.Shape "Declaration shapes" MojoSpec.Check.Shape (level := 1)}

{includeReadable "." MojoGrimoire.Check.Declarations "Declarations" MojoSpec.Check.Declarations (level := 1)}

{includeReadable "." MojoGrimoire.Check.TraitDecls "Traits of a program" MojoSpec.Check.TraitDecls (level := 1)}

{includeReadable "." MojoGrimoire.Check.PreludeTraits "Traits of the prelude" MojoSpec.Check.PreludeTraits (level := 1)}

{includeReadable "." MojoGrimoire.Check.Generics "Generic functions and their instances" MojoSpec.Check.Generics (level := 1)}

{includeReadable "." MojoGrimoire.Check.Traits "Declared traits" MojoSpec.Check.Traits (level := 1)}

{includeReadable "." MojoGrimoire.Check.Program "Programs" MojoSpec.Check.Program (level := 1)}

{includeReadable "." MojoGrimoire.Check.TypePhase "The type phase" MojoSpec.Check.TypePhase (level := 1)}

{includeReadable "." MojoGrimoire.Check.Need "What a statement needs" MojoSpec.Check.Need (level := 1)}

{includeReadable "." MojoGrimoire.Check.FirstError "The first error" MojoSpec.Check.FirstError (level := 1)}

{includeReadable "." MojoGrimoire.Check.Rounds "The rounds" MojoSpec.Check.Rounds (level := 1)}

{includeReadable "." MojoGrimoire.Check.SplitParts "Parts that die where paths split" MojoSpec.Check.SplitParts (level := 1)}

{includeReadable "." MojoGrimoire.Check.ReachedBodies "Bodies that a program reaches" MojoSpec.Check.ReachedBodies (level := 1)}

{includeReadable "." MojoGrimoire.Check.Inlining "Inlined and exported functions" MojoSpec.Check.Inlining (level := 1)}

{includeReadable "." MojoGrimoire.Check.Instantiate "Instantiation" MojoSpec.Check.Instantiate (level := 1)}
