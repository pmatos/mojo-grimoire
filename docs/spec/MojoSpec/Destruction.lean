import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Elab.BlockTable
import MojoSpec.Elab.BlockScope
import MojoSpec.Elab.Slots
import MojoSpec.Elab.Live
import MojoSpec.Elab.BlockBindings
import MojoSpec.Elab.Origins
import MojoSpec.Elab.PointerSlots
import MojoSpec.Elab.Valued
import MojoSpec.Elab.LiveStmt
import MojoSpec.Elab.Counted
import MojoSpec.Elab.OwnedPaths
import MojoSpec.Elab.OwnedIndex
import MojoSpec.Elab.LiveFormula
import MojoSpec.Elab.LiveSummary
import MojoSpec.Elab.LiveSummaryStmt
import MojoSpec.Elab.ExitSlots
import MojoSpec.Elab.LiveTree
import MojoSpec.Elab.ExitInputs
import MojoSpec.Elab.LiveTreeInputs
import MojoSpec.Elab.Temps
import MojoSpec.Check.InstTemps
import MojoSpec.Elab.KeepTemps
import MojoSpec.Elab.Late
import MojoSpec.Elab.GivenLast
import MojoSpec.Elab.PatternDeaths
import MojoSpec.Elab.Mark
import MojoSpec.Elab.ComparedOperands
import MojoSpec.Elab.Operands
import MojoSpec.Elab.LoadUses
import MojoSpec.Elab.CopyDrops
import MojoSpec.Elab.Operations
import MojoSpec.Elab.CallPlan
import MojoSpec.Elab.OperationFacts
import MojoSpec.Elab.OperationTransfers
import MojoSpec.Elab.Return
import MojoSpec.Elab.Dying
import MojoSpec.Elab.FinallyAssigns
import MojoSpec.Elab.ReadOrder
import MojoSpec.Elab.Parts
import MojoSpec.Elab.Assign
import MojoSpec.Elab.ExitOperands
import MojoSpec.Elab.ExitElaboration
import MojoSpec.Elab.ElaborateCongr
import MojoSpec.Elab.LoopWrites
import MojoSpec.Elab.LoopWritesScope
import MojoSpec.Parse.WholeDeaths
import MojoSpec.Elab.MustWrite
import MojoSpec.Elab.MustMembers
import MojoSpec.Elab.MustCtx
import MojoSpec.Elab.Flat
import MojoSpec.Elab.PathWork
import MojoSpec.Elab.LaterWrites
import MojoSpec.Elab.Statements
import MojoSpec.Elab.BlockPass
import MojoSpec.Elab.LiveLayers
import MojoSpec.Elab.BlockNames
import MojoSpec.Elab.BlockOperands
import MojoSpec.Elab.BlockStores
import MojoSpec.Elab.BlockSteps
import MojoSpec.Elab.BlockEdges
import MojoSpec.Elab.BlockPreparation
import MojoSpec.Elab.IndexedBlock
import MojoSpec.Elab.OperandDeaths
import MojoSpec.Elab.LiveHeld
import MojoSpec.Elab.TryEarly
import MojoSpec.Elab.RaiseEdges
import MojoSpec.Elab.RaisedEnds
import MojoSpec.Elab.Reached
import MojoSpec.Elab.Arms
import MojoSpec.Elab.AlikeArms
import MojoSpec.Elab.EraseCopy
import MojoSpec.Elab.Elaborate
import MojoSpec.Elab.UnreadCopies
import MojoSpec.Elab.SourceDeaths
import MojoSpec.Elab.CapturedNames
import MojoSpec.Elab.LentParams
import MojoSpec.Elab.ThroughReferences
import MojoSpec.Elab.OperandMoves
import MojoSpec.Elab.SilentMoves
import MojoSpec.Elab.RaisedResults
import MojoSpec.Elab.LastMoves
import MojoSpec.Elab.Program
import MojoSpec.Elab.ElaborateLive
import MojoSpec.Elab.ElaborateTree
import MojoSpec.Elab.InPlace
import MojoSpec.Elab.Strip
import MojoSpec.Elab.StripEdges
import MojoSpec.Elab.StripRaisedEnds
import MojoSpec.Elab.StripRead
import MojoSpec.Elab.Source

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on the destruction of values. It imports and includes the
section of each module of its area, in reading order, so that a new section
changes only this chapter (#525).
-/

#doc (Manual) "Destruction of values" =>

Mojo destroys each value as soon as possible, right after its last use.
This chapter says where that is. It makes each point of destruction
explicit as a `drop` of the value, so that execution destroys only what a
`drop` names and what remains when a function returns.

{includeReadable "." MojoGrimoire.Elab.BlockTable "First bindings of names" MojoSpec.Elab.BlockTable (level := 1)}

{includeReadable "." MojoGrimoire.Elab.BlockScope "Reference bindings in scope" MojoSpec.Elab.BlockScope (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Slots "Slots" MojoSpec.Elab.Slots (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Live "Uses, moves and liveness" MojoSpec.Elab.Live (level := 1)}

{includeReadable "." MojoGrimoire.Elab.BlockBindings "Extending a lexical scope" MojoSpec.Elab.BlockBindings (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Origins "The origins of references" MojoSpec.Elab.Origins (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Valued "The variables that hold a value" MojoSpec.Elab.Valued (level := 1)}

{includeReadable "." MojoGrimoire.Elab.PointerSlots "What a pointer keeps alive" MojoSpec.Elab.PointerSlots (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LiveStmt "The live slots of a statement" MojoSpec.Elab.LiveStmt (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Counted "Counting the work of a search" MojoSpec.Elab.Counted (level := 1)}

{includeReadable "." MojoGrimoire.Elab.OwnedPaths "Paths of owned slots" MojoSpec.Elab.OwnedPaths (level := 1)}

{includeReadable "." MojoGrimoire.Elab.OwnedIndex "Selecting owned slots in order" MojoSpec.Elab.OwnedIndex (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LiveFormula "Formulas over the live slots" MojoSpec.Elab.LiveFormula (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LiveSummary "Summaries of liveness" MojoSpec.Elab.LiveSummary (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LiveSummaryStmt "Summaries of statements" MojoSpec.Elab.LiveSummaryStmt (level := 1)}

{includeReadable "." MojoGrimoire.Elab.ExitSlots "Slots in scope at a loop exit" MojoSpec.Elab.ExitSlots (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LiveTree "The summaries of a body" MojoSpec.Elab.LiveTree (level := 1)}

{includeReadable "." MojoGrimoire.Elab.ExitInputs "The destinations inside a block" MojoSpec.Elab.ExitInputs (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LiveTreeInputs "The summaries with their destinations" MojoSpec.Elab.LiveTreeInputs (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Temps "Temporaries of returned references" MojoSpec.Elab.Temps (level := 1)}

{includeReadable "." MojoGrimoire.Check.InstTemps "Destruction of unnamed results" MojoSpec.Check.InstTemps (level := 1)}

{includeReadable "." MojoGrimoire.Elab.KeepTemps "Temporaries that stay" MojoSpec.Elab.KeepTemps (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Late "Subscripts read late" MojoSpec.Elab.Late (level := 1)}

{includeReadable "." MojoGrimoire.Elab.GivenLast "Values with pointers at their last use" MojoSpec.Elab.GivenLast (level := 1)}

{includeReadable "." MojoGrimoire.Elab.PatternDeaths "When the variables of a pattern die" MojoSpec.Elab.PatternDeaths (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Mark "Elements of an Int read late" MojoSpec.Elab.Mark (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Operands "What an operation destroys" MojoSpec.Elab.Operands (level := 1)}

{includeReadable "." MojoGrimoire.Elab.OperandDeaths "What dies among the operands" MojoSpec.Elab.OperandDeaths (level := 1)}

{includeReadable "." MojoGrimoire.Elab.ComparedOperands "Operands that are only looked at" MojoSpec.Elab.ComparedOperands (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LoadUses "What the operands read at their load" MojoSpec.Elab.LoadUses (level := 1)}

{includeReadable "." MojoGrimoire.Elab.CopyDrops "The order of a call's copies" MojoSpec.Elab.CopyDrops (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Operations "Destruction in operations" MojoSpec.Elab.Operations (level := 1)}

{includeReadable "." MojoGrimoire.Elab.CallPlan "Lifetimes of nested calls" MojoSpec.Elab.CallPlan (level := 1)}
{includeReadable "." MojoGrimoire.Elab.OperationFacts "What elaboration returns" MojoSpec.Elab.OperationFacts (level := 1)}

{includeReadable "." MojoGrimoire.Elab.OperationTransfers "What elaboration transfers" MojoSpec.Elab.OperationTransfers (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Return "The values of a return" MojoSpec.Elab.Return (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Parts "The assigned parts of a body" MojoSpec.Elab.Parts (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Assign "Assignments" MojoSpec.Elab.Assign (level := 1)}

{includeReadable "." MojoGrimoire.Elab.ExitOperands "Operands at a loop exit" MojoSpec.Elab.ExitOperands (level := 1)}

{includeReadable "." MojoGrimoire.Elab.ExitElaboration "Operations at a loop exit" MojoSpec.Elab.ExitElaboration (level := 1)}

{includeReadable "." MojoGrimoire.Elab.ElaborateCongr "Only which slots are live" MojoSpec.Elab.ElaborateCongr (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Dying "Parameters that die field by field" MojoSpec.Elab.Dying (level := 1)}

{includeReadable "." MojoGrimoire.Elab.FinallyAssigns "A cleanup that assigns to a field" MojoSpec.Elab.FinallyAssigns (level := 1)}

{includeReadable "." MojoGrimoire.Elab.ReadOrder "The order in which fields die" MojoSpec.Elab.ReadOrder (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LoopWrites "What an endless loop assigns" MojoSpec.Elab.LoopWrites (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LoopWritesScope "What an endless loop assigns, in two scopes" MojoSpec.Elab.LoopWritesScope (level := 1)}

{includeReadable "." MojoGrimoire.Parse.WholeDeaths "Structs that die whole before a store" MojoSpec.Parse.WholeDeaths (level := 1)}

{includeReadable "." MojoGrimoire.Elab.MustWrite "What each suffix assigns" MojoSpec.Elab.MustWrite (level := 1)}

{includeReadable "." MojoGrimoire.Elab.MustMembers "Writes across reference bindings" MojoSpec.Elab.MustMembers (level := 1)}

{includeReadable "." MojoGrimoire.Elab.MustCtx "Which operations depend on later writes" MojoSpec.Elab.MustCtx (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Flat "Writes that a statement can observe" MojoSpec.Elab.Flat (level := 1)}

{includeReadable "." MojoGrimoire.Elab.PathWork "Counting paths out of loops and cases" MojoSpec.Elab.PathWork (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LaterWrites "What later statements assign" MojoSpec.Elab.LaterWrites (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LiveHeld "Parts held at last use" MojoSpec.Elab.LiveHeld (level := 1)}

{includeReadable "." MojoGrimoire.Elab.TryEarly "Statements that may raise" MojoSpec.Elab.TryEarly (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Reached "Branches that can run" MojoSpec.Elab.Reached (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Arms "Completing branches and loops" MojoSpec.Elab.Arms (level := 1)}

{includeReadable "." MojoGrimoire.Elab.RaiseEdges "The two ways out of a statement that may raise" MojoSpec.Elab.RaiseEdges (level := 1)}

{includeReadable "." MojoGrimoire.Elab.RaisedEnds "What dies as the last call that may raise returns" MojoSpec.Elab.RaisedEnds (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Statements "Statements and blocks" MojoSpec.Elab.Statements (level := 1)}

{includeReadable "." MojoGrimoire.Elab.BlockPass "One pass over a body" MojoSpec.Elab.BlockPass (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LiveLayers "Ordered live slots" MojoSpec.Elab.LiveLayers (level := 1)}

{includeReadable "." MojoGrimoire.Elab.BlockNames "Order of local slots" MojoSpec.Elab.BlockNames (level := 1)}

{includeReadable "." MojoGrimoire.Elab.BlockOperands "Immediate operands" MojoSpec.Elab.BlockOperands (level := 1)}

{includeReadable "." MojoGrimoire.Elab.BlockStores "Deaths at a store" MojoSpec.Elab.BlockStores (level := 1)}

{includeReadable "." MojoGrimoire.Elab.BlockSteps "Live slots at simple statements" MojoSpec.Elab.BlockSteps (level := 1)}

{includeReadable "." MojoGrimoire.Elab.BlockEdges "Ordered deaths on control edges" MojoSpec.Elab.BlockEdges (level := 1)}

{includeReadable "." MojoGrimoire.Elab.BlockPreparation "Types before destruction" MojoSpec.Elab.BlockPreparation (level := 1)}

{includeReadable "." MojoGrimoire.Elab.IndexedBlock "Ownership and liveness through a block" MojoSpec.Elab.IndexedBlock (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Elaborate "Points of destruction" MojoSpec.Elab.Elaborate (level := 1)}

{includeReadable "." MojoGrimoire.Elab.UnreadCopies "Copies and results that nothing reads" MojoSpec.Elab.UnreadCopies (level := 1)}

{includeReadable "." MojoGrimoire.Elab.SourceDeaths "The death of what is copied" MojoSpec.Elab.SourceDeaths (level := 1)}

{includeReadable "." MojoGrimoire.Elab.CapturedNames "What a closure captured by reference" MojoSpec.Elab.CapturedNames (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LentParams "Arguments lent to generic parameters" MojoSpec.Elab.LentParams (level := 1)}

{includeReadable "." MojoGrimoire.Elab.ThroughReferences "Operands read through a reference" MojoSpec.Elab.ThroughReferences (level := 1)}

{includeReadable "." MojoGrimoire.Elab.OperandMoves "Moves and deaths among operands" MojoSpec.Elab.OperandMoves (level := 1)}

{includeReadable "." MojoGrimoire.Elab.SilentMoves "Moves that are not made" MojoSpec.Elab.SilentMoves (level := 1)}

{includeReadable "." MojoGrimoire.Elab.RaisedResults "Where the result of a call that may raise is built" MojoSpec.Elab.RaisedResults (level := 1)}

{includeReadable "." MojoGrimoire.Elab.LastMoves "Moves at a last use" MojoSpec.Elab.LastMoves (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Program "Programs made explicit" MojoSpec.Elab.Program (level := 1)}

{includeReadable "." MojoGrimoire.Elab.ElaborateLive "The liveness of the explicit form" MojoSpec.Elab.ElaborateLive (level := 1)}

{includeReadable "." MojoGrimoire.Elab.AlikeArms "Agreement of branches" MojoSpec.Elab.AlikeArms (level := 1)}

{includeReadable "." MojoGrimoire.Elab.ElaborateTree "Destruction from the summaries" MojoSpec.Elab.ElaborateTree (level := 1)}
{includeReadable "." MojoGrimoire.Elab.InPlace "Values built in place" MojoSpec.Elab.InPlace (level := 1)}

{includeReadable "." MojoGrimoire.Elab.EraseCopy "Erasing the copies of a cleanup" MojoSpec.Elab.EraseCopy (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Strip "Destruction adds only drops" MojoSpec.Elab.Strip (level := 1)}

{includeReadable "." MojoGrimoire.Elab.StripEdges "The ways of an error add only drops" MojoSpec.Elab.StripEdges (level := 1)}

{includeReadable "." MojoGrimoire.Elab.StripRaisedEnds "Ending values early adds only drops" MojoSpec.Elab.StripRaisedEnds (level := 1)}

{includeReadable "." MojoGrimoire.Elab.StripRead "Read order adds only drops" MojoSpec.Elab.StripRead (level := 1)}

{includeReadable "." MojoGrimoire.Elab.Source "Making ownership explicit in source programs" MojoSpec.Elab.Source (level := 1)}
