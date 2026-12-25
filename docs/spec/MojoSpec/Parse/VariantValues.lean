import VersoManual
import MojoGrimoire.Parse.VariantValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading and asking variants" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.typeOperand? MojoGrimoire.Parse.notAType MojoGrimoire.Parse.openGenerics MojoGrimoire.Parse.variantPlace?
*Rule: the value of a variant.* `v[T]`, for a type $`T` that $`v` lists, is the
place of its value. It can be read, assigned, changed in place, passed as
`mut` and referred to like an element of a list, and it is not copied for
that. It stops the program when $`v` holds a value of another type. Assigning
to it never changes the type that $`v` holds. For a type that $`v` does not list, it is
an error of the instantiation, `violatedConstraint`, after every error of a type.
A number, a text, `None` or a generic type without brackets of its own, as in `v[List]`, is a `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.bracketTexts MojoGrimoire.Parse.variantBrackets MojoGrimoire.Parse.variantArguments MojoGrimoire.Parse.variantCall? MojoGrimoire.Parse.typedMethodName
*Rule: calling a method for a type.* `isa`, `unwrap` and `unsafe_get` take one
type in brackets, and `replace` the type of the new value and then that of the old
one, in this order or by the names of the parameters. Too few or too many are an `arityMismatch`, and another name is an
`unexpectedKeyword`. `set` takes the type that its argument
has by itself: a literal its usual type, and nothing converts to a type that $`v`
lists. `set(init_with=f)` takes the type that $`f` gives, and `deinit_with(f)` that of the parameter of $`f`, which must
take one value, give none and not raise. A type that $`v` does not list is the error that `v[T]` gives, but
`V.is_type_supported[T]()` is `False` for it. A `set` that fits neither form, or whose variant may not change, is a `noMatchingMethod`.
:::

:::readable MojoGrimoire.Parse.chosenInit?
*Rule: `V.__init__[T](x)`.* It makes a variant of $`x`, whose type must be $`T`, or which is a number written out that becomes a
$`T`. So `Variant[Float64, String].__init__[Float64](3)` holds 3.0, where `Variant[Float64, String](3)` is an error.
:::

```pins

MojoGrimoire.Parse.typeOperand? 8663217641892209338

MojoGrimoire.Parse.variantPlace? 4702234684040622396

MojoGrimoire.Parse.variantArguments 1485904554677778586

MojoGrimoire.Parse.variantCall? 2563311122155999716

MojoGrimoire.Parse.typedMethodName 11253205020286784445

MojoGrimoire.Parse.notAType 4341912816662629773

MojoGrimoire.Parse.openGenerics 13849525963993131801

MojoGrimoire.Parse.bracketTexts 4301595261903749658

MojoGrimoire.Parse.variantBrackets 8736368479185360812

MojoGrimoire.Parse.chosenInit? 8858504028894971670
```
