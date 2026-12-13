import VersoManual
import MojoGrimoire.Soundness.ScalarFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness for programs of functions with struct parameters" =>

:::moduleDocs
:::

The program may have any number of functions. Each takes `Int` and `Bool` parameters by `read`, `var` or `mut`, or struct parameters by `read`. It may read scalar fields and return an `Int`, a `Bool` or `None`. Local lists of integers or Booleans can start blank or with a literal. The operations on them include `len`, indexing, whole-list and element assignment, `append` and `pop`.

Functions may call one another recursively. An argument can construct a struct with `@fieldwise_init` or an eligible explicit initializer. Every function and struct must pass validation. Structs have no destructor, and making destruction explicit leaves them unchanged.

A call passes distinct variables to its `mut` parameters, directly or through references. Once argument evaluation finishes, the function can change only those variables of the caller, preserving their types. A scalar passed by `read` or `var` is a copy. A construction passed to a struct parameter is a temporary that the call destroys on return.

Arithmetic and comparison operands and the arguments of a function, construction or `print` are evaluated left to right. Delayed reads use the store left by the last operand or argument. The operators `and` and `or` read the left operand first and evaluate the right operand only when the left does not decide the result.

:::readable MojoGrimoire.Soundness.sourceParams_of_fun MojoGrimoire.Soundness.lookup_absent MojoGrimoire.Soundness.lookup_structParams MojoGrimoire.Soundness.funStart_scalarVars
Every function parameter in a source program has an ordinary name. Looking up an absent name yields no entry. Among parameters with distinct names, the list of struct parameters records precisely the names and types of the struct parameters. When no scalar or struct parameter shares a name with a list variable or a reference, these parameters give the initial scope of the fragment.
:::

:::readable MojoGrimoire.Soundness.opBodyRuns
Suppose ordinary functions and eligible explicit initializers are safe at smaller fuel. Start a function body with its parameters bound to cells. Overlapping bindings are allowed only for read-only parameters. On success the body returns a value of its result type. The store can grow, but only parameter cells can change among the original cells. Every borrowed part retains a whole value of its type. In this fragment the body preserves every struct cell, so no mutable field paths are needed at scope exit.

Locals occupy fresh cells, except that a reference points into an existing cell. Cleanup at a return or at the end of the function destroys only owned locals and `var` parameters. Validation permits a reachable end only for a function returning `None`, and reaching that end yields `None`.
:::

:::readable MojoGrimoire.Soundness.opSafeCalls
Induction on fuel establishes call safety for ordinary functions and eligible explicit initializers together. There is no fuel below zero. At the next bound, each body can rely on both guarantees at the preceding bound. A function may therefore construct a struct whose initializer calls that function again.
:::

:::readable MojoGrimoire.Soundness.safeSourceInitializerWrites
For a valid source program without destructors, an initializer with the required signature and body completes its receiver on every successful exit. When the body relies on ordinary calls in the shared fragment, the joint induction supplies their safety.
:::

:::readable MojoGrimoire.Soundness.runOpFunctions
Every valid source program of the fragment of struct parameters, with its implicit operations made explicit once, finishes or reports an allowed error at every fuel and available stack depth. The run calls its `main`, which is safe like every other function. A call that never returns, such as a function that calls itself, runs out of fuel or stack. No execution of such a program gets stuck or is rejected.
:::

:::readable MojoGrimoire.Soundness.soundScalarFunctions
The guarantee applies in particular at the default stack depth: every program of scalar functions is a program of the first version of the fragment of list locals, and so of this fragment, and has it.
:::

```pins
MojoGrimoire.Soundness.sourceParams_of_fun 18191034817499981220

MojoGrimoire.Soundness.lookup_absent 13336377204584343871

MojoGrimoire.Soundness.lookup_structParams 14310301657606118400

MojoGrimoire.Soundness.funStart_scalarVars 10958547304720156136

MojoGrimoire.Soundness.opBodyRuns 13230691836112676095

MojoGrimoire.Soundness.opSafeCalls 11904703179445700343

MojoGrimoire.Soundness.runOpFunctions 9066149916552224687

MojoGrimoire.Soundness.soundScalarFunctions 11198637395752956447

MojoGrimoire.Soundness.safeSourceInitializerWrites 5663621646675866866
```
