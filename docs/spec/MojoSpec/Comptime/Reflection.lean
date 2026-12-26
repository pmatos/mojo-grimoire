import VersoManual
import MojoGrimoire.Comptime.Reflection
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Questions about a type: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.reflectWord MojoGrimoire.Comptime.answerText MojoGrimoire.Comptime.fullName MojoGrimoire.Comptime.baseOfName MojoGrimoire.Comptime.qualifiedName
*Rule: names.* `reflect[T].name()` is the name of `T` with its module and its
parameters, as `T` stands two types deep in the text of a value, and
`base_name()` leaves both out. `name[qualified_builtins=True]()` also gives the
modules of the types that otherwise stand without theirs, such as
`std.simd.SIMD`. A name is a constant of the type `StaticString`, but not one that is known before the
program is expanded, so it proves no claim. A type with a parameter that has no
text here is outside this semantics.
:::

:::readable MojoGrimoire.Comptime.isText
*Definition: a name held by a variable.* A variable that holds the name of a type is a
`StaticString`.
:::

:::readable MojoGrimoire.Comptime.libraryFieldCount MojoGrimoire.Comptime.fieldsOf MojoGrimoire.Comptime.holdsCases MojoGrimoire.Comptime.isUnknownType MojoGrimoire.Comptime.intConstant MojoGrimoire.Comptime.fieldCount
*Rule: fields.* A struct has the fields that it declares, in their order. A type
of the library has a number of fields too, but what they are is outside this
semantics. So has an `enum` or a `union`: one. The fields of a type parameter are unknown, and so is their number.
In an instance both are known, and may decide a `comptime if` or prove a claim.
:::

:::readable MojoGrimoire.Comptime.constantIndex MojoGrimoire.Comptime.fieldAt MojoGrimoire.Comptime.fieldTypeAt MojoGrimoire.Comptime.constantText MojoGrimoire.Comptime.fieldNamed MojoGrimoire.Comptime.fieldTypeNamed
*Rule: the type of a field.* `field_types()[i]` and `FieldAt[i].T` are the type
of the field with the index `i`, a constant, and `Field["x"].T` that of the field
named `x`. Where there is no such field the type is one of which nothing is
known, except that reached code that asks for an index out of range is
`failedEvaluation`.
:::

:::readable MojoGrimoire.Comptime.fieldGetter
*Rule: a reference to a field.* `field_ref[i](x)` is a call that returns a
reference to the field of `x` with the index `i`. It borrows the whole of `x`, so
while it is held no other field of `x` may be changed.
:::

:::readable MojoGrimoire.Comptime.rebound
*Rule: `rebind`.* `rebind[T](e)` is `e`, seen as a `T`. For all values of the
parameters the type of `e` may be another one than `T`. In an instance the two
must be one type, or it is `failedEvaluation`.
:::

:::readable MojoGrimoire.Comptime.ask MojoGrimoire.Comptime.askTypes
*Definition: the questions.* Each is a call on `reflect[T]` with constants in
brackets. `field_offset[name="x"]()` is the number of bytes before the field `x`,
and `field_index["x"]()` its index; for a name that no field has both are
`failedEvaluation`. `field_types().all_conforms_to[K]()` holds when the type of every field
has the trait `K`. `annotations()` is the empty tuple. A question that `reflect` does not know is
`unknownAttribute`.
:::

```pins
MojoGrimoire.Comptime.reflectWord 1381641842827183842

MojoGrimoire.Comptime.answerText 13770547610919618085

MojoGrimoire.Comptime.fullName 9942801299997301695

MojoGrimoire.Comptime.baseOfName 10821680850846861220

MojoGrimoire.Comptime.qualifiedName 14128030587570142993

MojoGrimoire.Comptime.libraryFieldCount 7888465391340420751

MojoGrimoire.Comptime.fieldsOf 7417110686678314226

MojoGrimoire.Comptime.isUnknownType 1686120325513399247

MojoGrimoire.Comptime.intConstant 6706763680100903623

MojoGrimoire.Comptime.fieldCount 4380629214840837394

MojoGrimoire.Comptime.constantIndex 6735008120873201450

MojoGrimoire.Comptime.fieldAt 11164114394283775238

MojoGrimoire.Comptime.fieldTypeAt 12771875359097852331

MojoGrimoire.Comptime.constantText 13670882226110048814

MojoGrimoire.Comptime.fieldNamed 8153635385420327487

MojoGrimoire.Comptime.fieldTypeNamed 12143351049154766711

MojoGrimoire.Comptime.fieldGetter 1988932947233903854

MojoGrimoire.Comptime.rebound 3983942548004081126

MojoGrimoire.Comptime.ask 2896106263699937528

MojoGrimoire.Comptime.askTypes 12450069178501182653

MojoGrimoire.Comptime.holdsCases 5517341469350241079

MojoGrimoire.Comptime.isText 561085264433481777
```
