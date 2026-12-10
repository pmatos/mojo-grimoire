import VersoManual
import MojoGrimoire.Soundness.StructFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness of read-only struct parameters" =>

:::moduleDocs (fingerprint := "275392036762942888")
:::

A program in this fragment can pass a struct made with a fieldwise initializer to a read-only parameter and read scalar fields through that parameter. It may read through nested fields and compose fieldwise constructions. The fragment also includes scalar functions with list locals initialized from literals and read through `len`.

:::readable MojoGrimoire.Soundness.StructFunctions.construction MojoGrimoire.Soundness.StructFunctions.structParam MojoGrimoire.Soundness.StructFunctions.structParams (fingerprint := "15821890107257286271")
A construction names a struct declared in the program with `@fieldwise_init` and no explicit `__init__`. It uses a name other than `len` or a method name. The struct is passed by reference and its fields are integers, booleans or structs. A struct parameter in the fragment is a `read` parameter of a struct declared in the program and passed by reference. A function's struct parameters are recorded with their types.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.fieldRoot MojoGrimoire.Soundness.StructFunctions.fieldPathTy MojoGrimoire.Soundness.StructFunctions.readsField (fingerprint := "17431589830378897101")
A chain of fields starts at a variable. Each next field takes its type from the enclosing struct's declaration. A field read in the fragment follows one or more fields from a struct parameter to a value of type `Int` or `Bool`.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.fieldExpr MojoGrimoire.Soundness.StructFunctions.fieldArg MojoGrimoire.Soundness.StructFunctions.fieldArgs (fingerprint := "3179814973879202428")
An expression in the fragment is an integer or boolean literal, a variable other than a struct parameter, a scalar field read, a call of a free function or an operator on such expressions. An argument can also be a fieldwise construction with arguments of the same form. A callee uses a name distinct from every struct parameter.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.listLiteralElems MojoGrimoire.Soundness.StructFunctions.structStmt MojoGrimoire.Soundness.StructFunctions.structBlock (fingerprint := "13616099253470351513")
A function can make calls, return scalar expressions, declare scalars and list locals, assign variables, print and use conditionals and loops. Scalar subexpressions belong to the fragment. List names appear only as an argument to the standard library's `len`, and list declarations have literals with elements in the list-local scalar grammar. A declaration or assignment uses a name distinct from every struct parameter. Each statement in a block follows these rules.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.structFun MojoGrimoire.Soundness.StructFunctions MojoGrimoire.Soundness.StructFunctions.ops (fingerprint := "13978578509087225538")
Each function takes scalar or read-only struct parameters, with names distinct from its list locals, and returns `None`, `Int` or `Bool` by value. Its body uses the statements of the fragment. Its program's struct declarations have no destructor and stay the same when destruction is made explicit. Every program of this fragment belongs to `OpFunctions`.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.fieldRoot_eq MojoGrimoire.Soundness.StructFunctions.fieldPathTy_eq MojoGrimoire.Soundness.StructFunctions.readsField_eq (fingerprint := "17167541326665098421")
The public and shared grammars agree on the root of a place, the type along its field path and the recognition of scalar field reads.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.fieldExpr_ops MojoGrimoire.Soundness.StructFunctions.fieldArg_ops MojoGrimoire.Soundness.StructFunctions.fieldArgs_ops MojoGrimoire.Soundness.StructFunctions.fieldArg_of_expr (fingerprint := "85032248857966746")
Every expression in the public grammar is an argument of it. Expressions and arguments in the public grammar also belong to the shared grammar. These inclusions hold for each argument in a list.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.fieldArgs_noElemMut MojoGrimoire.Soundness.StructFunctions.fieldArg_uses MojoGrimoire.Soundness.StructFunctions.fieldArgs_uses MojoGrimoire.Soundness.StructFunctions.fieldExpr_operand (fingerprint := "5461025271131935347")
The public grammar contains no read of a list element, so no call in it passes an element to a `mut` parameter. An expression or an argument that names a list local only in `len` therefore uses list names as the shared grammar allows with no reference names, and such an expression is an operand of the shared grammar.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.structStmt_ops MojoGrimoire.Soundness.StructFunctions.structBlock_ops (fingerprint := "8648765452527577563")
Each statement in the public grammar is also in the shared grammar with no reference names, and so is any block made from those statements.
:::

:::readable MojoGrimoire.Soundness.soundStructFunctions (fingerprint := "14227970972729617217")
Every valid source program in `StructFunctions` finishes, exhausts its execution budget or reports an out-of-bounds index at every fuel amount when run with destruction made explicit.
:::
