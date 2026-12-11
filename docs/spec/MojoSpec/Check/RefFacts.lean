import VersoManual
import MojoGrimoire.Check.RefFacts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Bindings to a place and reads through references" =>

:::moduleDocs
:::

A valid binding `ref x = p` to a place declares a fresh name, whose origins are the places that `p` may be. Here a reference is a variable bound with `ref`: a `ref` or `mut` parameter is not one, and an origin may be such a parameter. An origin always starts from a variable that is no reference, because a reference reached through another one takes over the other's origins. Where ownership is validated, a read through a reference needs the reference still valid and each of its origins initialized. A binding or a return locates the place without reading its value, so a bare or field place needs only a reference on the way to be valid, not to be initialized. The rule for a reference target also reads the container of a subscript (`readOuterIndexBase`), so that container must be initialized.

:::readable MojoGrimoire.Check.RefFacts.splitPlace_field MojoGrimoire.Check.RefFacts.splitPlace_index MojoGrimoire.Check.RefFacts.splitPlace_transferred MojoGrimoire.Check.RefFacts.rebase_var MojoGrimoire.Check.RefFacts.rebase_field MojoGrimoire.Check.RefFacts.rebase_index MojoGrimoire.Check.RefFacts.rebase_transferred MojoGrimoire.Check.RefFacts.resolvePlace_alias MojoGrimoire.Check.RefFacts.resolvePlace_plain
A field of a place, an element of it and the place reached through `q^` start from the same variable as the place. Rebasing a place onto an origin replaces its variable by the origin and keeps each field, index and `q^` above it. A place reached through a reference may be the same place in each of the reference's origins, and a place whose variable is no reference may only be itself.
:::

:::readable MojoGrimoire.Check.RefFacts.Rooted
*Definition: rooted references.* The references among the variables in scope are rooted when each origin of each reference starts from a variable in scope that is no reference.
:::

:::readable MojoGrimoire.Check.RefFacts.Rooted.resolve MojoGrimoire.Check.RefFacts.Rooted.push
When the references are rooted, the places that a place may be start from variables in scope that are no references, if the place itself starts from a variable in scope. A new variable of a fresh name keeps the references rooted, provided that its own origins, when it is a reference, start from such variables.
:::

:::readable MojoGrimoire.Check.RefFacts.typedFirst_throw
An operation that is always rejected stays rejected when its operands are typed first.
:::

:::readable MojoGrimoire.Check.RefFacts.refTarget_place
A valid reference to a place points into the places that the place may be, as they stand once its indices are validated. The place is located there, which changes nothing and reads no bare or field value. The rule also reads the container of a subscript before locating the place; these lemmas record the indices and the location, not that read.
:::

:::readable MojoGrimoire.Check.RefFacts.refOfPlace_ok MojoGrimoire.Check.RefFacts.readPlace_refOfPlace MojoGrimoire.Check.RefFacts.locatePlace_refOfPlace MojoGrimoire.Check.RefFacts.readOuterIndexBase_readonly MojoGrimoire.Check.RefFacts.readBase_locatePlace_refOfPlace
Reading or locating a place and taking the reference it gives reads the variables in scope and changes nothing: the place's type and the places it may be are what the place gives, and the state stays where it was. A `ref` binding of a place with no memory origin is rejected on the way.
:::

:::readable MojoGrimoire.Check.RefFacts.refPlace_ok
A valid binding of `ref` to a place declares a name that no variable in scope has. It validates the indices of the place and locates it, and the rule reads the container of a subscript first. It adds one variable, wholly initialized. That variable is a reference whose origins are the places that the place may be. It may point into a temporary exactly when the place is reached through a reference that may. A bare or field place itself need not be initialized: a binding is no use of it.
:::

:::readable MojoGrimoire.Check.RefFacts.readPlace_root MojoGrimoire.Check.RefFacts.locatePlace_root
A valid read or reference target starts from a variable in scope.
:::

:::readable MojoGrimoire.Check.RefFacts.origins_ready MojoGrimoire.Check.RefFacts.readAlias_ok
Where ownership is validated, a valid read through a reference finds the reference not invalidated, the variable of each of its origins in scope, and the same place in each origin initialized.
:::

```pins
MojoGrimoire.Check.RefFacts.splitPlace_field 7665143644821698686

MojoGrimoire.Check.RefFacts.splitPlace_index 7859068305068708480

MojoGrimoire.Check.RefFacts.splitPlace_transferred 13333633166793769750

MojoGrimoire.Check.RefFacts.rebase_var 9174747516050941319

MojoGrimoire.Check.RefFacts.rebase_field 381641855337172755

MojoGrimoire.Check.RefFacts.rebase_index 5661231331428102248

MojoGrimoire.Check.RefFacts.rebase_transferred 5471159696163071066

MojoGrimoire.Check.RefFacts.resolvePlace_alias 13770143533567686762

MojoGrimoire.Check.RefFacts.resolvePlace_plain 3986511630588135166

MojoGrimoire.Check.RefFacts.Rooted 3554145576542223703

MojoGrimoire.Check.RefFacts.Rooted.resolve 16776452074008895024

MojoGrimoire.Check.RefFacts.Rooted.push 17084898081440912252

MojoGrimoire.Check.RefFacts.typedFirst_throw 10169527132606996072

MojoGrimoire.Check.RefFacts.refTarget_place 3866813114772699223

MojoGrimoire.Check.RefFacts.refOfPlace_ok 17049477703138003981

MojoGrimoire.Check.RefFacts.readPlace_refOfPlace 2451524218690097838

MojoGrimoire.Check.RefFacts.locatePlace_refOfPlace 7218124479951948919

MojoGrimoire.Check.RefFacts.readOuterIndexBase_readonly 12872318163532179225

MojoGrimoire.Check.RefFacts.readBase_locatePlace_refOfPlace 6561773924036292511

MojoGrimoire.Check.RefFacts.refPlace_ok 14483128004058165193

MojoGrimoire.Check.RefFacts.readPlace_root 1828018076953395920

MojoGrimoire.Check.RefFacts.locatePlace_root 18075243678197285210

MojoGrimoire.Check.RefFacts.origins_ready 5960364385492004120

MojoGrimoire.Check.RefFacts.readAlias_ok 17524547881750794496
```
