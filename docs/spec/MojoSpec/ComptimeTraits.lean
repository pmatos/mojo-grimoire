import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Comptime.Members
import MojoSpec.Comptime.DefaultMethods
import MojoSpec.Comptime.Promises
import MojoSpec.Comptime.CopiedPlaces
import MojoSpec.Comptime.KnownMembers
import MojoSpec.Comptime.HeldMembers
import MojoSpec.Comptime.HeldArguments
import MojoSpec.Comptime.ReferredElements
import MojoSpec.Parse.OpenOptionals
import MojoSpec.Comptime.SignatureClaims
import MojoSpec.Comptime.TraitClauses
import MojoSpec.Comptime.ClaimedEnds
import MojoSpec.Comptime.ClaimedViews
import MojoSpec.Comptime.IteratorTrait
import MojoSpec.Comptime.TraitDefaults
import MojoSpec.Comptime.TraitParts
import MojoSpec.Comptime.Conditions
import MojoSpec.Comptime.BoundedType
import MojoSpec.Comptime.Grant

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on traits in compile-time code. It imports and includes the section of
each module of its area, in reading order, so that a new section changes only
this chapter (#525).
-/

#doc (Manual) "Traits in compile-time code" =>

A trait says what a type must have, and code that is generic over types may use what the
bounds of its parameters promise. The sections here say what a trait asks for and gives,
what generic code may do with a member that a trait fixes, and which conditions a type
must meet for a method or a trait to be there.

{includeReadable "." MojoGrimoire.Comptime.Members "The members that a trait asks for" MojoSpec.Comptime.Members (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.DefaultMethods "Default methods" MojoSpec.Comptime.DefaultMethods (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Promises "What the bounds of a type parameter promise" MojoSpec.Comptime.Promises (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.CopiedPlaces "Copies in generic code" MojoSpec.Comptime.CopiedPlaces (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.KnownMembers "Members that a trait fixes" MojoSpec.Comptime.KnownMembers (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.HeldMembers "Lists of members that a trait fixes" MojoSpec.Comptime.HeldMembers (level := 1)}

{includeReadable "." MojoGrimoire.Parse.OpenOptionals "Loops over an optional value of a type parameter" MojoSpec.Parse.OpenOptionals (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ReferredElements "Where the elements of an iterable end" MojoSpec.Comptime.ReferredElements (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.HeldArguments "Arguments of a type that a trait fixes" MojoSpec.Comptime.HeldArguments (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.SignatureClaims "Claims in a signature" MojoSpec.Comptime.SignatureClaims (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TraitClauses "Signatures that a trait cannot have" MojoSpec.Comptime.TraitClauses (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ClaimedEnds "Ends that a claim gives" MojoSpec.Comptime.ClaimedEnds (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.ClaimedViews "Where a claim ends" MojoSpec.Comptime.ClaimedViews (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.IteratorTrait "Iterators in generic code" MojoSpec.Comptime.IteratorTrait (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TraitDefaults "Default values that a trait declares" MojoSpec.Comptime.TraitDefaults (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.TraitParts "Traits of types that hold values" MojoSpec.Comptime.TraitParts (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Conditions "Traits and methods with a condition" MojoSpec.Comptime.Conditions (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.BoundedType "Type parameters as types" MojoSpec.Comptime.BoundedType (level := 1)}

{includeReadable "." MojoGrimoire.Comptime.Grant "What a claim gives a type" MojoSpec.Comptime.Grant (level := 1)}
