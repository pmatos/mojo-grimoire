import VersoManual
import MojoGrimoire.Soundness.ScalarCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validity of scalar variable reads" =>

:::moduleDocs
:::

On a reachable path, reading an integer or Boolean variable, owned, `read` or `mut`, requires its entire value to be definitely initialized. The same initialization requirement applies when the expression yields a copy or a reference.

:::readable MojoGrimoire.Soundness.Strict MojoGrimoire.Soundness.ScalarMode MojoGrimoire.Soundness.ScalarMode.changes
Ownership is validated at a point that is reachable, in the flow phase. Elsewhere, in unreachable code or in the type phase, validation checks only names and types. The scalar results hold in both phases, as long as validation is not asked to run every check everywhere. The mode of a state does not depend on the changes it records.
:::

:::readable MojoGrimoire.Soundness.RefLocal MojoGrimoire.Soundness.LocalVars
*Definition: the variables of a function with list variables, references and struct parameters.* A reference of the function is one that its reference names name. It is no list variable and no struct parameter, it is an `Int` or a `Bool`, and its only origin is a whole variable; it may point into no temporary. Every other variable is held as a scalar variable is, owned, `read` or `mut`, and no reference name names it. One that the function's struct parameters name is `read` and of the struct type they give it. Any other is an `Int` or a `Bool` unless the function's list variables name it, and then a list of either.
:::

:::readable MojoGrimoire.Soundness.VarShape MojoGrimoire.Soundness.LocalVars.shape
*Definition: the shape of a variable that a reference may name.* A variable has this shape when it is no reference, or when it is a reference whose only origin is a whole variable and which may point into no temporary. Each variable of the frame of a function has it.
:::

:::readable MojoGrimoire.Soundness.LocalVars.access MojoGrimoire.Soundness.LocalVars.notScalarAccess MojoGrimoire.Soundness.LocalVars.scalar MojoGrimoire.Soundness.LocalVars.list MojoGrimoire.Soundness.LocalVars.ty MojoGrimoire.Soundness.LocalVars.struct MojoGrimoire.Soundness.LocalVars.varOrigins
A variable that no reference name names, or that is neither an `Int` nor a `Bool`, is held as a scalar variable is. One that neither the list variables, the reference names nor the struct parameters name is a scalar. Every variable is a scalar, a list or a struct, and a variable that the struct parameters name is `read` and of the type they give it. Every origin of every reference is a whole variable.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.indicesOf_var MojoGrimoire.Soundness.ScalarCheck.lookup_found MojoGrimoire.Soundness.ScalarCheck.typeOf_var
A variable name denotes its innermost matching binding. Its place has the type declared by that binding. Resolving a plain name preserves the validation state and introduces no subscript to validate.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.bindOk MojoGrimoire.Soundness.ScalarCheck.bindError
For consecutive validation steps, the second step takes the value and state produced by the first. An error in the first step ends validation there.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.readPlace_access MojoGrimoire.Soundness.ScalarCheck.readPlace_scalar MojoGrimoire.Soundness.ScalarCheck.readPlace_unreadable
Reading a variable that is owned, `read` or `mut`, and so not a reference bound with `ref`, requires its initialization and gives its type. When the whole value is initialized, the read succeeds with the variable's type and keeps the state. On a reachable path in the flow phase, a moved or uninitialized part makes the read invalid.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.implicitScalar
Integers and Booleans admit implicit copying, which keeps the validation state.
:::

:::readable MojoGrimoire.Soundness.unknownVariable
An unbound name is invalid in both copy and reference contexts.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.flowCheckAt_loose MojoGrimoire.Soundness.ScalarCheck.readPlace_loose MojoGrimoire.Soundness.readPlaceAs MojoGrimoire.Soundness.checkedVariableAs
Where ownership is not validated, the checks of ownership are skipped, and reading a scalar variable, owned, `read` or `mut`, succeeds whatever its initialization, changing nothing. Reading such a variable therefore gives its type and keeps the state in either case; where ownership is validated, the variable is initialized. A valid use of such a variable therefore has its declared type and preserves the validation state in either phase of validation, whether or not it is reachable; where ownership is validated, the variable is initialized.
:::

```pins
MojoGrimoire.Soundness.Strict 6545945447193186614

MojoGrimoire.Soundness.ScalarMode 18356191956735266376

MojoGrimoire.Soundness.ScalarMode.changes 15915497995763276170

MojoGrimoire.Soundness.RefLocal 4945551610964591402

MojoGrimoire.Soundness.LocalVars 15915768346649458941

MojoGrimoire.Soundness.VarShape 1224001722363333335

MojoGrimoire.Soundness.LocalVars.shape 2535653716096290235

MojoGrimoire.Soundness.LocalVars.access 17837563697428193236

MojoGrimoire.Soundness.LocalVars.notScalarAccess 14735846837448967535

MojoGrimoire.Soundness.LocalVars.scalar 3572575915152152349

MojoGrimoire.Soundness.LocalVars.list 16621726163083485120

MojoGrimoire.Soundness.LocalVars.ty 5224028960156676758

MojoGrimoire.Soundness.LocalVars.struct 8020684042127278862

MojoGrimoire.Soundness.LocalVars.varOrigins 12123466678222780217

MojoGrimoire.Soundness.ScalarCheck.indicesOf_var 5050689740956684671

MojoGrimoire.Soundness.ScalarCheck.lookup_found 1539218657517497261

MojoGrimoire.Soundness.ScalarCheck.typeOf_var 3858912775998453187

MojoGrimoire.Soundness.ScalarCheck.bindOk 1476219079248468110

MojoGrimoire.Soundness.ScalarCheck.bindError 4160640720572716161

MojoGrimoire.Soundness.ScalarCheck.readPlace_access 11314600440024322443

MojoGrimoire.Soundness.ScalarCheck.readPlace_scalar 9041394734166538054

MojoGrimoire.Soundness.ScalarCheck.readPlace_unreadable 6909048299606939598

MojoGrimoire.Soundness.ScalarCheck.implicitScalar 10306887581723046194

MojoGrimoire.Soundness.unknownVariable 17132939247555837839

MojoGrimoire.Soundness.ScalarCheck.flowCheckAt_loose 11940569013101998587

MojoGrimoire.Soundness.ScalarCheck.readPlace_loose 6176695963869184694

MojoGrimoire.Soundness.readPlaceAs 16238781840898314804

MojoGrimoire.Soundness.checkedVariableAs 13528506083655416345
```
