import VersoManual
import MojoGrimoire.Check.ArgCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with an argument, case by case" =>

:::moduleDocs (fingerprint := "16629877513613051901")
:::

Validation checks the arguments of a call against its parameters: by their form, at the parameter's convention, located where they are passed by reference, read again once every argument is evaluated, and recorded as changed when passed `mut`. Each fact below states one case.

:::readable MojoGrimoire.Check.checkArg_place MojoGrimoire.Check.checkArg_transfer MojoGrimoire.Check.checkArg_operand MojoGrimoire.Check.passExprArg_eq MojoGrimoire.Check.passPlace_read MojoGrimoire.Check.passPlace_owned MojoGrimoire.Check.passPlace_mutable MojoGrimoire.Check.passIntElem_eq (fingerprint := "14547468230524787698")
A place passed to a parameter has its indices checked and is passed at the parameter's convention: read for `read`, copied for `var`, read and required mutable for `mut`. A transfer `q^` is checked as a transfer of `q`, and passed `mut` it is a value that cannot change. Any other operand but a literal list and a transfer is checked as a value when its parameter takes it by value or it is located nowhere, as a construction is; passed `mut`, such an operand is rejected. An operand located somewhere and taken by reference is checked where it is located, and passed `mut` it must be a place that may change. Only a place passed `mut` or `ref` may be the element of an `Int`, which
is passed as the temporary Mojo passes instead of at the convention.
:::

:::readable MojoGrimoire.Check.locOf_eq MojoGrimoire.Check.possibleLocation_eq MojoGrimoire.Check.locOfAs_int MojoGrimoire.Check.locOfAs_bool MojoGrimoire.Check.locOfAs_unary MojoGrimoire.Check.locOfAs_binary MojoGrimoire.Check.locOfAs_call (fingerprint := "8142732107191556810")
A literal and an operator are located nowhere. A call of a callee that returns no reference is located nowhere, unless a variable hides its callee, and then nowhere that may change.
:::

:::readable MojoGrimoire.Check.locationArgs_nil MojoGrimoire.Check.locationArgs_cons_nil MojoGrimoire.Check.locationArgs_cons MojoGrimoire.Check.consumedArgs_nil MojoGrimoire.Check.consumedArgs_cons MojoGrimoire.Check.consumedArgs_of_noTransfer MojoGrimoire.Check.changedArgs_nil MojoGrimoire.Check.changedArgs_cons_nil MojoGrimoire.Check.changedArgs_cons (fingerprint := "16376431543027323666")
The arguments passed as locations are those not passed by value: a place as the places it may be, and any other argument where it is located. A transfer is the place it transfers, mutably when its parameter is `var`. A call consumes the place of each `var` or `deinit` argument that is a transfer, and changes the places passed `mut`, those passed `ref` that validation may take as passed mutably, and where other arguments of such parameters are located.
:::

:::readable MojoGrimoire.Check.lateLocs_place MojoGrimoire.Check.lateLocs_call MojoGrimoire.Check.lateLocs_int MojoGrimoire.Check.lateLocs_bool MojoGrimoire.Check.lateLocs_unary MojoGrimoire.Check.lateLocs_binary MojoGrimoire.Check.locsOf_eq (fingerprint := "12298990619992250687")
A place is read late as itself; a literal, an operator and a call that reads no getter late are read late from where they are located.
:::

:::readable MojoGrimoire.Check.recheckLocs_nil MojoGrimoire.Check.recheckLocs_cons MojoGrimoire.Check.recheckPlaces_eq MojoGrimoire.Check.recheckLiterals_cons MojoGrimoire.Check.recheckLiterals_cons_nil MojoGrimoire.Check.recheckLiterals_nil (fingerprint := "18053963956384792338")
Reading places again reads each place of each argument and requires it unchanged since that argument was checked. An argument with no literal reads no literal again, and arguments with no positions left read none.
:::

:::readable MojoGrimoire.Check.returnsRef_call MojoGrimoire.Check.returnsRef_int MojoGrimoire.Check.returnsRef_bool MojoGrimoire.Check.returnsRef_place MojoGrimoire.Check.returnsRef_unary MojoGrimoire.Check.returnsRef_binary MojoGrimoire.Check.copiedValue_place MojoGrimoire.Check.copiedValue_call MojoGrimoire.Check.copiedValue_int MojoGrimoire.Check.copiedValue_bool MojoGrimoire.Check.copiedValue_unary MojoGrimoire.Check.copiedValue_binary (fingerprint := "13087376200651257097")
A literal, a place and an operator return no reference, and a call returns one when its signature has an origin. Checking a place as a value copies it, a call copies what it gives when it returns a reference and no variable hides its callee, and a literal or an operator copies nothing.
:::
