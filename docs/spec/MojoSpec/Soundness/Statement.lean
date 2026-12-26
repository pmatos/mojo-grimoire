import VersoManual
import MojoGrimoire.Soundness.Statement
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checker soundness" =>

:::moduleDocs
:::

The statement of soundness: a program that validation accepts runs
without an ownership or a type error. A fragment specifies the syntax
covered by a proof. Acceptance is validation's verdict, and evaluation
starts from the program with its destruction made explicit.

:::readable MojoGrimoire.Soundness.Allowed MojoGrimoire.Soundness.SoundOn
For each source program in the fragment that validation accepts, run it, with its destruction made explicit, at the default depth. At every amount of fuel it must finish, end itself with a code other than 0, exhaust fuel or depth, stop at an out-of-bounds index, at a negative exponent or at an operation outside the subset, or propagate an unhandled error. Soundness excludes an ownership or type error, the error for an address where no value is and a data race. It says nothing of a run after it leaves the subset.
:::

:::readable MojoGrimoire.Soundness.run_of_accepted MojoGrimoire.Soundness.SoundOn.run
On an accepted program, running it as a whole and executing it with its destruction made explicit give exactly the same outcome, including printed output. Soundness therefore applies to running a program.
:::

:::readable MojoGrimoire.Soundness.scalarExpr MojoGrimoire.Soundness.scalarArgs MojoGrimoire.Soundness.scalarStmt MojoGrimoire.Soundness.scalarBlock MojoGrimoire.Soundness.ScalarMain
The scalar fragment has a single parameterless `main` returning `None`, declared `raises` or not. Its expressions are integer and Boolean literals, variables, calls whose arguments are themselves expressions of the fragment, whatever the name called, and operators: negation, inversion, `not`, the truth test, addition, subtraction, multiplication, floor division, remainder, the comparisons, `and` and `or`. A call may run a function of the program or the standard library's `len`. Its statements are `pass`, scalar declarations (with or without an initializer), assignment to a variable, `print`, `if`, `while`, a call of a function, whose result is discarded, and `return`, with a scalar value or none. The grammar allows arbitrary nesting and places no bound on iteration. Validation supplies the typing and initialization conditions.
:::

:::readable MojoGrimoire.Soundness.scalarArgs_eq_all MojoGrimoire.Soundness.scalarCall_args
The arguments of a call are in the fragment when each of them is, and those of a call of the fragment are.
:::

:::readable MojoGrimoire.Soundness.scalarParam MojoGrimoire.Soundness.scalarFun
A scalar parameter is an `Int` or a `Bool`, passed `read`, `var` or `mut`. A scalar function takes scalar parameters, returns `None`, `Int` or `Bool`, has no origin and has a body in the scalar grammar.
:::

:::readable MojoGrimoire.Soundness.structFree MojoGrimoire.Soundness.callsFree MojoGrimoire.Soundness.callsFreeArgs MojoGrimoire.Soundness.stmtFree MojoGrimoire.Soundness.blockFree
A call of `f` runs no code of a struct when no struct of the program has the name `f`, which would construct it, and, when `f` names the method `m` of a struct `S` as `S.m`, the program declares no struct `S`. An expression, a list of them, a statement or a block of the scalar grammar runs no code of a struct when none of its calls does; the predicate says nothing of the forms outside that grammar.
:::

:::readable MojoGrimoire.Soundness.ScalarFunctions MojoGrimoire.Soundness.scalarParam_parts MojoGrimoire.Soundness.scalarFun_parts
The fragment of scalar functions has any number of scalar functions, under any names, whose bodies run no code of a struct, beside structs that declare no destructor and that destruction made explicit leaves as they are. No call in a function body constructs a struct, so the program makes no struct value. Validation requires one of them to be `main`. A body may call any of them, itself included, so recursion is part of the fragment.
:::

:::readable MojoGrimoire.Soundness.structFree_nil MojoGrimoire.Soundness.callsFree_nil MojoGrimoire.Soundness.callsFreeArgs_nil MojoGrimoire.Soundness.stmtFree_nil MojoGrimoire.Soundness.blockFree_nil MojoGrimoire.Soundness.ScalarMain.functions
In a program with no structs, no call runs code of a struct, nor does any expression, statement or block. The single scalar main is therefore one program of the fragment of scalar functions.
:::

:::readable MojoGrimoire.Soundness.run_empty MojoGrimoire.Soundness.empty_alone MojoGrimoire.Soundness.allowed_of_empty
A call of an empty function that a program can write comes to nothing, or its fuel ends before it. It leaves the surroundings as they were, so nothing is left to do after it. Both are permitted outcomes of a run. Such a call never pauses, so its thread has one turn.
:::

:::readable MojoGrimoire.Soundness.elabFun_empty MojoGrimoire.Soundness.elabProgram_empty
*Theorem: an empty program stays as it is.* Making destruction explicit adds nothing
to a function with an empty body, nor to a program whose only function is an empty
`main`.
:::

:::readable MojoGrimoire.Soundness.soundEmptyMain
The explicit empty main, declared `raises` or not, has a permitted outcome for every fuel setting, including settings too small to finish the call or its cleanup.
:::

```pins
MojoGrimoire.Soundness.Allowed 14502604893199921038

MojoGrimoire.Soundness.SoundOn 15021271102352277875

MojoGrimoire.Soundness.run_of_accepted 3561800294624949411

MojoGrimoire.Soundness.SoundOn.run 12093366696089007864

MojoGrimoire.Soundness.scalarExpr 15280793230937356883

MojoGrimoire.Soundness.scalarArgs 6297084286258992488

MojoGrimoire.Soundness.scalarStmt 15464856070859799317

MojoGrimoire.Soundness.scalarBlock 6801613838443522352

MojoGrimoire.Soundness.ScalarMain 11110070260384935084

MojoGrimoire.Soundness.scalarArgs_eq_all 11625140151017556535

MojoGrimoire.Soundness.scalarCall_args 11519193969044119206

MojoGrimoire.Soundness.scalarParam 17184391260877844976

MojoGrimoire.Soundness.scalarFun 15066100445092109102

MojoGrimoire.Soundness.structFree 3477850648548405576

MojoGrimoire.Soundness.callsFree 9140304465804851669

MojoGrimoire.Soundness.callsFreeArgs 360054386298993936

MojoGrimoire.Soundness.stmtFree 4919409407392503881

MojoGrimoire.Soundness.blockFree 14414000791140416262

MojoGrimoire.Soundness.ScalarFunctions 11858077962467577966

MojoGrimoire.Soundness.scalarParam_parts 14538799793629850790

MojoGrimoire.Soundness.scalarFun_parts 9411381434039231831

MojoGrimoire.Soundness.structFree_nil 10022798209715642854

MojoGrimoire.Soundness.callsFree_nil 18052667095773384105

MojoGrimoire.Soundness.callsFreeArgs_nil 241580495709659488

MojoGrimoire.Soundness.stmtFree_nil 18125379592962763778

MojoGrimoire.Soundness.blockFree_nil 17783150280689771522

MojoGrimoire.Soundness.ScalarMain.functions 4425742144448713088

MojoGrimoire.Soundness.soundEmptyMain 5220097015816682686

MojoGrimoire.Soundness.run_empty 16190783191885401079

MojoGrimoire.Soundness.allowed_of_empty 7328100942365958844

MojoGrimoire.Soundness.empty_alone 1101607992225339393

MojoGrimoire.Soundness.elabFun_empty 9595265105511765180

MojoGrimoire.Soundness.elabProgram_empty 10165795675187036940
```
