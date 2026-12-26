import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Core.Variant
import MojoSpec.Parse.CaseTypes
import MojoSpec.Parse.CaseMethods
import MojoSpec.Parse.CaseErrors
import MojoSpec.Parse.CaseValues
import MojoSpec.Parse.ExpectedMembers
import MojoSpec.Parse.MemberOperands
import MojoSpec.Parse.UntypedArguments
import MojoSpec.Parse.UntypedOperands
import MojoSpec.Parse.NamedBraces
import MojoSpec.Parse.ListPatterns
import MojoSpec.Parse.InferElements
import MojoSpec.Parse.PatternReads
import MojoSpec.Parse.PatternTests
import MojoSpec.Parse.PatternCoverage
import MojoSpec.Parse.MatchTree
import MojoSpec.Parse.MatchTake
import MojoSpec.Parse.Matching

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on pattern matching. It imports and includes the section of each
module of its area, in reading order, so that a new section changes only this
chapter (#525).
-/

#doc (Manual) "Pattern matching" =>

An `enum` is a type whose values are its cases, and a `union` one whose cases
hold values. `match` chooses a block by the case and the parts of a value, and
`if case`, `while case` and `guard case` ask for one pattern.

Three ideas explain it. A pattern is a list of tests, made from left to right,
and a `match` tries its cases in order. A name in a pattern is a reference to a
part of the value, or with `var` a variable of its own. And a value that
belongs to the `match` alone can be taken apart: its parts then move into the
variables. This chapter says what each statement does in terms of ordinary
ones, tests, references, copies and moves, and the later chapters say what
those do. A `Variant` of the library, whose values are of one of several types,
is stored as the values of a `union` are.

{includeReadable "." MojoGrimoire.Parse.CaseTypes "The members of an enum and a union" MojoSpec.Parse.CaseTypes (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CaseMethods "Comparing and writing values with cases" MojoSpec.Parse.CaseMethods (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CaseErrors "Valid declarations of an enum and a union" MojoSpec.Parse.CaseErrors (level := 1)}

{includeReadable "." MojoGrimoire.Parse.CaseValues "Naming a case" MojoSpec.Parse.CaseValues (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ExpectedMembers "A member of the expected type" MojoSpec.Parse.ExpectedMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.MemberOperands "Members and braces beside operators, and members in calls" MojoSpec.Parse.MemberOperands (level := 1)}

{includeReadable "." MojoGrimoire.Parse.UntypedOperands "Operands with no type of their own" MojoSpec.Parse.UntypedOperands (level := 1)}

{includeReadable "." MojoGrimoire.Parse.UntypedArguments "Arguments with no type of their own" MojoSpec.Parse.UntypedArguments (level := 1)}

{includeReadable "." MojoGrimoire.Parse.NamedBraces "Braces with names" MojoSpec.Parse.NamedBraces (level := 1)}

{includeReadable "." MojoGrimoire.Parse.ListPatterns "The parts of a list pattern" MojoSpec.Parse.ListPatterns (level := 1)}

{includeReadable "." MojoGrimoire.Parse.InferElements "Taking a sequence apart" MojoSpec.Parse.InferElements (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PatternReads "When a pattern reads a part" MojoSpec.Parse.PatternReads (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PatternTests "What a pattern tests" MojoSpec.Parse.PatternTests (level := 1)}

{includeReadable "." MojoGrimoire.Parse.PatternCoverage "When the cases cover a type" MojoSpec.Parse.PatternCoverage (level := 1)}

{includeReadable "." MojoGrimoire.Parse.MatchTree "The order of the tests" MojoSpec.Parse.MatchTree (level := 1)}

{includeReadable "." MojoGrimoire.Parse.MatchTake "Taking a value apart" MojoSpec.Parse.MatchTake (level := 1)}

{includeReadable "." MojoGrimoire.Parse.Matching "The statements with patterns" MojoSpec.Parse.Matching (level := 1)}

{includeReadable "." MojoGrimoire.Core.Variant "The types of variants" MojoSpec.Core.Variant (level := 1)}
