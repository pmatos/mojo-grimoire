import VersoManual
import MojoGrimoire.Soundness.Statement
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checker soundness" =>

:::moduleDocs (fingerprint := "7714283312012382680")
:::

The statement of soundness: a program that validation accepts runs
without an ownership or a type error. A fragment specifies the syntax
covered by a proof. Acceptance is validation's verdict, and evaluation
starts from the program with its destruction made explicit.

:::readable MojoGrimoire.Soundness.Allowed MojoGrimoire.Soundness.SoundOn (fingerprint := "6331403124429071487")
For each source program in the fragment that validation accepts, run it, with its destruction made explicit, at the default depth. At every amount of fuel it must finish, exhaust fuel or depth, or stop at an out-of-bounds index. An ownership or type error is excluded.
:::

:::readable MojoGrimoire.Soundness.run_of_accepted MojoGrimoire.Soundness.SoundOn.run (fingerprint := "3949507236629755500")
On an accepted program, running it as a whole and executing it with its destruction made explicit give exactly the same outcome, including printed output. Soundness therefore applies to running a program.
:::

:::readable MojoGrimoire.Soundness.scalarExpr MojoGrimoire.Soundness.scalarArgs MojoGrimoire.Soundness.scalarStmt MojoGrimoire.Soundness.scalarBlock MojoGrimoire.Soundness.ScalarMain (fingerprint := "1202724478339730913")
The scalar fragment has a single parameterless `main` returning `None`. Its expressions are integer and Boolean literals, variables, calls whose arguments are themselves expressions of the fragment, whatever the name called, and unary and binary operators. A call may run a function of the program or the standard library's `len`. Its statements are `pass`, scalar declarations (with or without an initializer), assignment to a variable, `print`, `if`, `while`, a call of a function, whose result is discarded, and `return`, with a scalar value or none. The grammar allows arbitrary nesting and places no bound on iteration. Validation supplies the typing and initialization conditions.
:::

:::readable MojoGrimoire.Soundness.scalarArgs_eq_all MojoGrimoire.Soundness.scalarArgs_mem MojoGrimoire.Soundness.scalarCall_args MojoGrimoire.Soundness.scalarPlace_var MojoGrimoire.Soundness.scalarExpr_induct (fingerprint := "10289249343122608330")
The arguments of a call are in the fragment when each of them is, so each argument of a call of the fragment is an expression of the fragment. A place of the fragment is a variable. A property holds of every expression when it holds of the literals, of the variables, of each call whose arguments have it, of each operator applied to operands that have it, and of every expression outside the fragment.
:::

:::readable MojoGrimoire.Soundness.scalarParam MojoGrimoire.Soundness.scalarFun (fingerprint := "17488279221943889577")
A scalar parameter is an `Int` or a `Bool`, passed `read`, `var` or `mut`. A scalar function takes scalar parameters, returns `None`, `Int` or `Bool`, has no origin and has a body in the scalar grammar.
:::

:::readable MojoGrimoire.Soundness.structFree MojoGrimoire.Soundness.callsFree MojoGrimoire.Soundness.callsFreeArgs MojoGrimoire.Soundness.stmtFree MojoGrimoire.Soundness.blockFree (fingerprint := "12927869162569740263")
A call of `f` runs no code of a struct when no struct of the program has the name `f`, which would construct it, and, when `f` names the method `m` of a struct `S` as `S.m`, the program declares no struct `S`. An expression, a list of them, a statement or a block of the scalar grammar runs no code of a struct when none of its calls does; the predicate says nothing of the forms outside that grammar.
:::

:::readable MojoGrimoire.Soundness.ScalarFunctions MojoGrimoire.Soundness.scalarParam_parts MojoGrimoire.Soundness.scalarFun_parts (fingerprint := "3467803188702073297")
The fragment of scalar functions has any number of scalar functions, under any names, whose bodies run no code of a struct, beside structs that declare no destructor and that destruction made explicit leaves as they are. No call in a function body constructs a struct, so the program makes no struct value. Validation requires one of them to be `main`. A body may call any of them, itself included, so recursion is part of the fragment.
:::

:::readable MojoGrimoire.Soundness.structFree_nil MojoGrimoire.Soundness.callsFree_nil MojoGrimoire.Soundness.callsFreeArgs_nil MojoGrimoire.Soundness.stmtFree_nil MojoGrimoire.Soundness.blockFree_nil MojoGrimoire.Soundness.ScalarMain.functions (fingerprint := "827888416537211460")
In a program with no structs, no call runs code of a struct, nor does any expression, statement or block. The single scalar main is therefore one program of the fragment of scalar functions.
:::

:::readable MojoGrimoire.Soundness.soundEmptyMain (fingerprint := "1440040450761337491")
The explicit empty main has a permitted outcome for every fuel setting, including settings too small to finish the call or its cleanup.
:::
