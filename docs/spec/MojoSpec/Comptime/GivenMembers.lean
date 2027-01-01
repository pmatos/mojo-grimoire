import VersoManual
import MojoGrimoire.Comptime.GivenMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a trait from an extension needs" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.ownTraitsOnly MojoGrimoire.Comptime.withGivenValues MojoGrimoire.Comptime.lacksForGiven
*Rule: traits that no extension can give.* The traits that say how a value is copied, moved, destroyed or iterated
come from the struct alone. So does every constant that a trait asks for, even one with a default value, and a
method whose type names such a constant never meets what the trait asks.
:::

:::readable MojoGrimoire.Comptime.givenMarkers MojoGrimoire.Comptime.unmetOpen MojoGrimoire.Comptime.declaredGiven
*Rule: what is missing.* When a trait that an extension lists is not met, the struct is reported, after the errors of all
members. Each requirement needs exactly one method that fits, of the struct or of the extensions that give the trait.
When a trait asks for several methods of one name, each has its own parameters that only a name can fill.
A struct with a `where` cannot get a trait that asks for a method.
:::

```pins

MojoGrimoire.Comptime.ownTraitsOnly 15844411241038992455

MojoGrimoire.Comptime.withGivenValues 15697008896210544704

MojoGrimoire.Comptime.lacksForGiven 15628271315169513161

MojoGrimoire.Comptime.declaredGiven 16116797195748309912

MojoGrimoire.Comptime.givenMarkers 1453827139129996650

MojoGrimoire.Comptime.unmetOpen 10055328986626433389

```
