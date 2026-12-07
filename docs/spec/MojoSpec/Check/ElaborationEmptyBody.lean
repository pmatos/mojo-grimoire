import VersoManual
import MojoGrimoire.Check.ElaborationEmptyBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validity of empty functions and methods" =>

:::moduleDocs (fingerprint := "9904629032102254165")
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.empty_verdict MojoGrimoire.Check.FunctionExitPreservation.validTy_names (fingerprint := "510719255627449064")
With ordinary parameters and a value result, an empty body is valid at its end after the signature is accepted. A declared non-void result reports a missing return. Which types are admissible in a signature depends only on the struct names in the program.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.checkBody_empty_elabProgram MojoGrimoire.Check.FunctionExitPreservation.checkFun_empty MojoGrimoire.Check.FunctionExitPreservation.checkMethod_empty (fingerprint := "3717974202352046321")
Making ownership explicit in the entire program gives each empty value-returning function and method exactly its original verdict when its parameters use ordinary conventions. This includes the names and types of parameters, operator arity, the method receiver, convention errors and the missing return when a result is required.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.conventions_member MojoGrimoire.Check.FunctionExitPreservation.good_origin (fingerprint := "5241330743647360869")
A successful free-function signature excludes output parameters. An empty body that is accepted without a missing return cannot have a reference origin. A void result forbids one, and any other declared result requires a return.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.checkFun_accepted_empty MojoGrimoire.Check.FunctionExitPreservation.checkMethod_accepted_empty (fingerprint := "3467273484560618290")
If an empty free function or method is accepted with no missing return, its explicit form in the program with ownership operations is accepted with exactly the same instantiation events. The original successful verdict supplies the required origin fact; the free function's signature supplies its parameter conventions, and the method's are given. The rule covers any number of managed arguments, including mixtures of owned, mutable and borrowed values.
:::
