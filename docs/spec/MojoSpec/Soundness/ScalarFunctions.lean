import VersoManual
import MojoGrimoire.Soundness.ScalarFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness for programs of functions with struct parameters" =>

:::moduleDocs
:::

Soundness extends from a single main to programs with any number of functions over `Int` and `Bool`, which take `Int` and `Bool` parameters, passed `read`, `var` or `mut`, and `read` parameters of a struct type, may declare `List[Int]` and `List[Bool]` locals, blank or from literals, read them through `len` and their elements by index, and change them by assigning a whole list or one element, by `append` and by `pop`, may read the `Int` and `Bool` fields of their struct parameters, may call each other, recursively too, with scalar arguments and with constructions of `@fieldwise_init` structs, and may return an `Int` or a `Bool`. The program's structs have no destructor, and making destruction explicit leaves them as they are. Every function and every struct must pass validation. A call passes to its `mut` parameters variables, or references to variables, that reach distinct variables, and changes, of its caller's variables, only those it reaches, each to another value of its type; an `Int` or a `Bool` passed `read` or `var` is a copy, and a construction passed to a struct parameter is a temporary, which the call destroys once the function returns. The operands of an arithmetic operator or a comparison, and the arguments of a call, of a construction or of `print`, are evaluated left to right, and read only once every one is evaluated; `and` and `or` read their left operand before the right one runs, and run the right one only when the left one does not decide.

:::readable MojoGrimoire.Soundness.sourceParams_of_fun MojoGrimoire.Soundness.paramState_scalar MojoGrimoire.Soundness.paramState_struct MojoGrimoire.Soundness.funStart_names MojoGrimoire.Soundness.lookup_absent MojoGrimoire.Soundness.lookup_structParams MojoGrimoire.Soundness.funStart_scalarVars
The parameters of every function of a source program have ordinary names. Validation holds a scalar parameter as a variable of its name and type, owned exactly when the parameter is `var`, read-only when it is `read` and mutable when it is `mut`, and initialized, and a struct parameter as a read-only variable of its name and type. A function starts with its parameters as its variables, listed in the reverse of their order. A name that no entry of a list has is looked up in it in vain, and among parameters of distinct names the struct parameters name each struct parameter, with its type, and no other. A function whose scalar and struct parameters, none named like a list variable or a reference, have distinct ordinary names therefore starts from a scope of the fragment, whose struct parameters are its own.
:::

:::readable MojoGrimoire.Soundness.ParamCells.names MojoGrimoire.Soundness.ParamCells.frame
The variables that bind the parameters of a function have the parameters' names. When the parameters are scalar or struct parameters and have distinct names, in a program with no destructor, those variables form a frame with the variables that validation starts the function's body from: none is a reference, and two of them share a cell only when both are `read` parameters, which validation holds read-only.
:::

:::readable MojoGrimoire.Soundness.opBodyRuns
The body of every function of a valid program of the fragment of struct parameters, run from variables that bind its parameters to cells, which two parameters share only when both are `read`, is safe at some fuel when every function is safe to call with less fuel. It gives back a value of the function's result type, only grows the store, changes no cell of the store it started from but those of its parameters, and leaves a whole value of its type in the cell of each `read` and `mut` parameter: its locals live in new cells or, a reference bound with `ref`, in the cell of the variable it points into, and its final cleanup, or the cleanup of a `return`, destroys only its owned locals and `var` parameters. A body whose end is reachable belongs to a function that returns `None`, since a valid program has no missing return, and reaching the end gives back `None`.
:::

:::readable MojoGrimoire.Soundness.opSafeCalls
By induction on fuel, every function of such a program is safe to call at every fuel. There is no fuel below zero, and the body of a function run at some fuel calls functions only with less.
:::

:::readable MojoGrimoire.Soundness.runOpFunctions
Every valid source program of the fragment of struct parameters, with its implicit operations made explicit once, finishes or reports an allowed error at every fuel and available stack depth. The run calls its `main`, which is safe like every other function. A call that never returns, such as a function that calls itself, runs out of fuel or stack. No execution of such a program gets stuck or is rejected.
:::

:::readable MojoGrimoire.Soundness.soundListFunctions MojoGrimoire.Soundness.soundScalarFunctions
The guarantee applies in particular at the default stack depth: every program of the fragment of list locals, and so every program of scalar functions, is a program of this fragment, and has it.
:::

```pins
MojoGrimoire.Soundness.sourceParams_of_fun 18191034817499981220

MojoGrimoire.Soundness.paramState_scalar 14135784897806484185

MojoGrimoire.Soundness.paramState_struct 5375769773199543500

MojoGrimoire.Soundness.funStart_names 16430949722267573381

MojoGrimoire.Soundness.lookup_absent 13336377204584343871

MojoGrimoire.Soundness.lookup_structParams 14310301657606118400

MojoGrimoire.Soundness.funStart_scalarVars 10958547304720156136

MojoGrimoire.Soundness.ParamCells.names 16159785468114447431

MojoGrimoire.Soundness.ParamCells.frame 17054740940715774740

MojoGrimoire.Soundness.opBodyRuns 13230691836112676095

MojoGrimoire.Soundness.opSafeCalls 11904703179445700343

MojoGrimoire.Soundness.runOpFunctions 9066149916552224687

MojoGrimoire.Soundness.soundListFunctions 16086946737826504694

MojoGrimoire.Soundness.soundScalarFunctions 11198637395752956447
```
