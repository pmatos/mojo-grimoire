import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Parse.LoopElements
import MojoSpec.Parse.Loops
import MojoSpec.Parse.DictLoops
import MojoSpec.Parse.OwnLoops
import MojoSpec.Parse.LoopElse
import MojoSpec.Parse.LoopRounds
import MojoSpec.Parse.StoredTarget
import MojoSpec.Parse.IteratorNames
import MojoSpec.Parse.Iterators
import MojoSpec.Parse.IteratorCalls
import MojoSpec.Parse.IteratorSteps
import MojoSpec.Parse.IteratorTypes
import MojoSpec.Parse.IteratorSource
import MojoSpec.Parse.IteratorValues
import MojoSpec.Parse.IteratorLoops
import MojoSpec.Parse.TextLoops
import MojoSpec.Parse.TextIters
import MojoSpec.Parse.TextIterSource
import MojoSpec.Parse.ViewTuples

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on loops and iterators. It imports and includes the section of
each module of its area, in reading order, so that a new section changes only
this chapter (#525).
-/

#doc (Manual) "Loops and iterators" =>

A `for` loop goes through the elements of a list, a dictionary, a text, or
any value that gives an iterator, and a program can hold an iterator in a
variable. This chapter gives the types of iterators, what each of them does,
and the simpler loop that a `for` stands for.

{includeReadable "." MojoGrimoire.Parse.LoopElements "The loop over an iterator" MojoSpec.Parse.LoopElements (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Loops "Traversals" MojoSpec.Parse.Loops (level := 1)}

{includeReadable "." MojoGrimoire.Parse.DictLoops "Loops over dictionaries, sets and deques" MojoSpec.Parse.DictLoops (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OwnLoops "Loops over iterators of the program" MojoSpec.Parse.OwnLoops (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LoopElse "The else block of a loop" MojoSpec.Parse.LoopElse (level := 1)}

{includeReadable "." MojoGrimoire.Parse.LoopRounds "How long a loop needs its iterator" MojoSpec.Parse.LoopRounds (level := 1)}

{includeReadable "." MojoGrimoire.Parse.StoredTarget "Loops that assign to a place" MojoSpec.Parse.StoredTarget (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IteratorNames "The names of iterators in a loop" MojoSpec.Parse.IteratorNames (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Iterators "Loops over iterators of iterators" MojoSpec.Parse.Iterators (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IteratorCalls "Calls that make iterators" MojoSpec.Parse.IteratorCalls (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IteratorSteps "The steps of an iterator" MojoSpec.Parse.IteratorSteps (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IteratorTypes "The types of iterators" MojoSpec.Parse.IteratorTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IteratorSource "What each iterator does" MojoSpec.Parse.IteratorSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IteratorValues "Iterators as values" MojoSpec.Parse.IteratorValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.IteratorLoops "Loops over the iterators of a variable" MojoSpec.Parse.IteratorLoops (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TextLoops "Loops over a text" MojoSpec.Parse.TextLoops (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TextIters "Functions of an iterator over a text" MojoSpec.Parse.TextIters (level := 1)}

{includeReadable "." MojoGrimoire.Parse.TextIterSource "What each iterator over a text does" MojoSpec.Parse.TextIterSource (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ViewTuples "Loops over views side by side" MojoSpec.Parse.ViewTuples (level := 1)}
