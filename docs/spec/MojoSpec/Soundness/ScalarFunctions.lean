import VersoManual
import MojoGrimoire.Soundness.ScalarFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness for programs of functions with list locals" =>

:::moduleDocs (fingerprint := "16330169873112400979")
:::

Soundness extends from a single main to programs with any number of functions over Int and Bool, which take `Int` and `Bool` parameters, passed `read`, `var` or `mut`, may declare `List[Int]` and `List[Bool]` locals from literals and read them through `len`, may call each other with scalar arguments, recursively too, and may return an Int or a Bool. The program may also declare structs that have no destructor and that making destruction explicit leaves as they are, when no call in a function body, nor an element of a list literal, runs their code. Every function and every struct must pass validation. A call passes distinct variables to its `mut` parameters, and changes, of its caller's variables, only those, each to another value of its type; an `Int` or a `Bool` passed `read` or `var` is a copy. The operands of an arithmetic operator or a comparison, and the arguments of a call or of `print`, are evaluated left to right, and read only once every one is evaluated; `and` and `or` read their left operand before the right one runs, and run the right one only when the left one does not decide.

:::readable MojoGrimoire.Soundness.sourceParams_of_fun MojoGrimoire.Soundness.paramState_scalar MojoGrimoire.Soundness.funStart_names MojoGrimoire.Soundness.funStart_scalarVars (fingerprint := "5322215992921069219")
The parameters of every function of a source program have ordinary names. Validation holds a scalar parameter as a variable of its name and type, owned exactly when the parameter is `var`, read-only when it is `read` and mutable when it is `mut`, and initialized. A function starts with its parameters as its variables, listed in the reverse of their order. A function whose scalar parameters, none named like a list variable, have distinct ordinary names therefore starts from a scalar scope.
:::

:::readable MojoGrimoire.Soundness.ParamCells.names MojoGrimoire.Soundness.ParamCells.frame (fingerprint := "4965977892575505276")
The variables that bind the parameters of a function have the parameters' names. When the parameters are scalar and have distinct names, those variables form a frame with the variables that validation starts the function's body from.
:::

:::readable MojoGrimoire.Soundness.listBodyRuns (fingerprint := "16124304357472556122")
The body of every function of a valid program of the fragment of list locals, run from variables that bind its parameters to cells of their own, is safe at some fuel when every function is safe to call with less fuel. It gives back a value of the function's result type, only grows the store, changes no cell of the store it started from but those of its parameters, and leaves a scalar of its type in the cell of each `read` and `mut` parameter: its locals live in new cells, and its final cleanup, or the cleanup of a `return`, destroys only its owned locals and `var` parameters. A body whose end is reachable belongs to a function that returns `None`, since a valid program has no missing return, and reaching the end gives back `None`.
:::

:::readable MojoGrimoire.Soundness.listSafeCalls (fingerprint := "7271563574661320544")
By induction on fuel, every function of such a program is safe to call at every fuel. There is no fuel below zero, and the body of a function run at some fuel calls functions only with less.
:::

:::readable MojoGrimoire.Soundness.runListFunctions (fingerprint := "14617214347229603719")
Every valid source program of the fragment of list locals, with its implicit operations made explicit once, finishes or reports an allowed error at every fuel and available stack depth. The run calls its `main`, which is safe like every other function. A call that never returns, such as a function that calls itself, runs out of fuel or stack. No execution of such a program gets stuck or is rejected.
:::

:::readable MojoGrimoire.Soundness.soundListFunctions MojoGrimoire.Soundness.soundScalarFunctions (fingerprint := "782767665680934010")
The guarantee applies in particular at the default stack depth, and so to every program of scalar functions, which is a program of this fragment.
:::
