import VersoManual
import MojoGrimoire.Soundness.ScalarCallOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call inside an expression" =>

:::moduleDocs
:::

In a program of the fragment of struct parameters, a call of a function of the program, of the standard library's `len` or of its `print` may appear as a statement, as an operand of an operator, as an argument of another call, as the value of a declaration, an assignment or a `return`, as a printed value or as a condition, and a construction as an argument of a call or of another construction. Wherever it appears, validating it reads the state and records only the changes of the variables it passes `mut`, the same however the value is used. Mutable arguments must reach distinct variables. Forwarded struct arguments may share a location, even when mutable arguments occur between them. A valid call of a function gives each argument its parameter's type, and has its function's result type; a valid construction gives each argument its field’s type or the type of its explicit parameter, and has the type of its struct; a valid call of the standard library's `len` has an `Int` or a list variable as its argument, and the type `Int`; a valid call of `print`, which no function or struct of the program named `print` and no variable of that name hides, has each argument at a printable scalar type, and the type `None`. The position may still reject that type: a call that gives back `None` cannot be printed, nor initialize an `Int`.

:::readable MojoGrimoire.Soundness.rejectCalledVar_unbound
A variable of type `Int` or `Bool`, or a list, cannot be called. When every variable named `f` is one of these, a valid call `f(...)` therefore names no variable `f`: a local of that name hides the function, and the call is invalid.
:::

:::readable MojoGrimoire.Soundness.setBack MojoGrimoire.Soundness.typeFirstReads MojoGrimoire.Soundness.resolveCalleeReads MojoGrimoire.Soundness.requireInPlaceReads
A step that puts back the state it started from reads the state. So does typing the arguments of a call before its first, resolving the signature of its callee, and requiring that the receiver of a method that changes it in place may change.
:::

:::readable MojoGrimoire.Soundness.lenOperand
In a program of the fragment of struct parameters that declares neither a struct nor a function named `len`, and where no variable of that name is visible, validating `len` of an argument of the fragment whose own validation reads the state reads the state, and succeeds only when the argument is an `Int`: `len` of a `Bool`, of `None` or of a struct is invalid. A place argument is read where it is; any other is validated once it is located.
:::

:::readable MojoGrimoire.Soundness.lenAnyOperand
In a program of the fragment that declares neither a struct nor a function named `len`, and where no variable of that name is visible, a valid call of `len` of one argument of the fragment, the call using list variables and references only where the fragment allows, whose own validation reads the state unless it is a list variable, reads the state, and is the standard library's `len` of an `Int` or of a list variable.
:::

:::readable MojoGrimoire.Soundness.checkedNamedCall
A call to an ordinary function that no variable hides takes arguments of the declared types and gives the declared result type. Mutable arguments reach distinct variables. This rule also applies during construction. A call can read a field of an incomplete receiver if that field is initialized.
:::

:::readable MojoGrimoire.Soundness.checkedCallOperand
In a program of the fragment of struct parameters and a frame of variables, each a reference of the function or owned, `read` or `mut`, each an `Int` or a `Bool`, a list of either when the function's list variables name it, or a struct when it is one of the function's struct parameters, which are `read`, when a call or a construction that is an argument of the fragment uses list variables and references only where the fragment allows and validating each ordinary argument with allowed uses of list variables and references reads the state, validating the call reads the state, however its value is used. A forwarded argument borrows a struct of the receiving parameter’s type. A valid call runs a function of the program that no variable hides, passes one argument of its parameter's type for each parameter, a variable that may be changed for each `mut` parameter, no two of which reach the same variable, and has the function's result type. A valid construction names a struct that no variable hides, passes one argument for each field or each explicit parameter after the receiver, and has the type of the struct. The same exclusivity rule applies to mutable initializer parameters. A valid call of `len` with one argument, when the program declares no function of that name, is the standard library's `len` of an `Int` or of a list variable, of the type `Int`. A valid call of `print`, when the program declares no function or struct of that name and no variable hides it, is the standard library's `print`, of the type `None`.
:::

```pins
MojoGrimoire.Soundness.rejectCalledVar_unbound 7206181471725030069

MojoGrimoire.Soundness.setBack 11117201951719570428

MojoGrimoire.Soundness.typeFirstReads 12650984981498563929

MojoGrimoire.Soundness.requireInPlaceReads 9833680072944575574

MojoGrimoire.Soundness.lenOperand 10932273482405861808

MojoGrimoire.Soundness.lenAnyOperand 16634857654180324138

MojoGrimoire.Soundness.checkedCallOperand 9006066566470482793

MojoGrimoire.Soundness.resolveCalleeReads 16385344386549878949

MojoGrimoire.Soundness.checkedNamedCall 9327092686410582927
```
