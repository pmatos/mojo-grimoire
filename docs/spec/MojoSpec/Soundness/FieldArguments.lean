import VersoManual
import MojoGrimoire.Soundness.FieldArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Passing checked field arguments" =>

:::moduleDocs
:::

Consider a call `offset(q.a, q.a, q.b)` whose parameters are `mut a: Int`, `x: Int` and `mut b: Int`. The middle argument is a scalar copy. It can name the very field borrowed for the first parameter. The two mutable arguments must name disjoint parts.

:::readable MojoGrimoire.Soundness.FieldParam MojoGrimoire.Soundness.FieldParam.mode MojoGrimoire.Soundness.FieldParam.noOut MojoGrimoire.Soundness.FieldSource
A direct argument starts from a struct variable or a borrowed scalar and follows a declared field path, possibly empty. The parameter either borrows a struct or scalar by location, or reads an `Int` or `Bool` by value. Output parameters and register-passable structs passed by value lie outside this rule.
:::

:::readable MojoGrimoire.Soundness.fieldBasis MojoGrimoire.Soundness.CheckedFieldArg MojoGrimoire.Soundness.checkFieldArg
In the caller's frame, a direct argument starts from a whole struct or
a scalar. Following its fields again gives a whole struct or a scalar.
Thus a conversion between function types with different parameter
names cannot apply. Successful validation gives the parameter's type at the end of the field chain and records the place read. For a mutable argument it also gives permission to change the variable at the start of the chain.
:::

:::readable MojoGrimoire.Soundness.fieldBase
The variable at the start of the field chain holds a complete value. A borrowed scalar can name a scalar cell or a part of a struct cell.
:::

:::readable MojoGrimoire.Soundness.PreparedField MojoGrimoire.Soundness.CheckedFieldArg.prepare
Locating the argument appends the fields to the variable's path in its cell. A borrow keeps the resulting reference. A scalar copy retains the location until the value is loaded. Neither case needs a temporary.
:::

:::readable MojoGrimoire.Soundness.checkedFieldArgs
In a frame of complete values, a call that validates against its signature pairs the arguments and parameters in order. The borrowed locations satisfy exclusivity and every mutable argument starts at a writable variable.
:::

:::readable MojoGrimoire.Soundness.evalArgs_fields MojoGrimoire.Soundness.FieldBindings MojoGrimoire.Soundness.prepareCheckedFields MojoGrimoire.Soundness.bindCheckedFields
When all arguments have this form, evaluating them preserves the machine and their order. For a valid call expression with a resolved signature, loading and binding give each parameter a complete value of its type. Only a read-only parameter can receive a fresh cell for a scalar copy. Binding leaves existing cells unchanged. Each binding in an existing cell retains its source place and the permission required for its convention.
:::

```pins
MojoGrimoire.Soundness.FieldParam 11572946711554587992

MojoGrimoire.Soundness.FieldParam.mode 3899230357849392521

MojoGrimoire.Soundness.FieldSource 2523390444071203554

MojoGrimoire.Soundness.CheckedFieldArg 8566357245979034767

MojoGrimoire.Soundness.checkFieldArg 17845592895738530858

MojoGrimoire.Soundness.PreparedField 8913402498253196056

MojoGrimoire.Soundness.CheckedFieldArg.prepare 1870540858594751031

MojoGrimoire.Soundness.evalArgs_fields 11976554480366891549

MojoGrimoire.Soundness.bindCheckedFields 11723300864815552670

MojoGrimoire.Soundness.FieldBindings 1142581388850048246

MojoGrimoire.Soundness.prepareCheckedFields 16238206392700469938

MojoGrimoire.Soundness.FieldParam.noOut 5980143852458795270

MojoGrimoire.Soundness.fieldBase 11265135477637402083

MojoGrimoire.Soundness.checkedFieldArgs 4782824719400310445

MojoGrimoire.Soundness.fieldBasis 17678413712936502610
```
