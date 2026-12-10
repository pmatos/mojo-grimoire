import VersoManual
import MojoGrimoire.Check.ArgCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with an argument, case by case" =>

:::moduleDocs
:::

Validation checks the arguments of a call against its parameters: by their form, at the parameter's convention, located where they are passed by reference, read again once every argument is evaluated, and recorded as changed when passed `mut`. Each fact below states one case.

:::readable MojoGrimoire.Check.checkArg_place MojoGrimoire.Check.checkArg_transfer MojoGrimoire.Check.checkArg_operand MojoGrimoire.Check.passExprArg_eq MojoGrimoire.Check.passPlace_read MojoGrimoire.Check.passPlace_owned MojoGrimoire.Check.passPlace_mutable MojoGrimoire.Check.passIntElem_eq
Each argument here is checked on its own, with nothing after it to wait for. A place passed to a parameter has its indices checked and is passed at the parameter's convention: read for `read`, copied for `var`, read and required mutable for `mut`, before its type fits. A transfer `q^` is checked as a transfer of `q`, and passed `mut` it is a value that cannot change. Any other operand but a literal list and a transfer is checked as a value when its parameter takes it by value or it is located nowhere, as a construction is; passed `mut`, such an operand is rejected. An operand located somewhere and taken by reference is checked where it is located, and passed `mut` it must be a place that may change, before its type fits. Only a place passed `mut` or `ref` may be the element of an `Int`, which
is passed as the temporary Mojo passes instead of at the convention.
:::

:::readable MojoGrimoire.Check.locOf_eq MojoGrimoire.Check.possibleLocation_eq MojoGrimoire.Check.locOfAs_int MojoGrimoire.Check.locOfAs_bool MojoGrimoire.Check.locOfAs_unary MojoGrimoire.Check.locOfAs_binary MojoGrimoire.Check.locOfAs_call
A literal and an operator are located nowhere. A call of a callee that returns no reference is located nowhere, unless a variable hides its callee, and then nowhere that may change.
:::

:::readable MojoGrimoire.Check.locationArgs_nil MojoGrimoire.Check.locationArgs_cons_nil MojoGrimoire.Check.locationArgs_cons MojoGrimoire.Check.consumedArgs_nil MojoGrimoire.Check.consumedArgs_cons MojoGrimoire.Check.consumedArgs_of_noTransfer MojoGrimoire.Check.changedArgs_nil MojoGrimoire.Check.changedArgs_cons_nil MojoGrimoire.Check.changedArgs_cons
The arguments passed as locations are those not passed by value: a place as the places it may be, and any other argument where it is located. A transfer is the place it transfers, mutably when its parameter is `var`. A call consumes the place of each `var` or `deinit` argument that is a transfer, and changes the places passed `mut`, those passed `ref` that validation may take as passed mutably, and where other arguments of such parameters are located.
:::

:::readable MojoGrimoire.Check.lateLocs_place MojoGrimoire.Check.lateLocs_call MojoGrimoire.Check.lateLocs_int MojoGrimoire.Check.lateLocs_bool MojoGrimoire.Check.lateLocs_unary MojoGrimoire.Check.lateLocs_binary MojoGrimoire.Check.locsOf_eq
A place is read late as itself; a literal, an operator and a call that reads no getter late are read late from where they are located.
:::

:::readable MojoGrimoire.Check.recheckLocs_nil MojoGrimoire.Check.recheckLocs_cons MojoGrimoire.Check.recheckPlaces_eq MojoGrimoire.Check.recheckLiterals_cons MojoGrimoire.Check.recheckLiterals_cons_nil MojoGrimoire.Check.recheckLiterals_nil
Reading places again reads each place of each argument and requires it unchanged since that argument was checked. An argument with no literal reads no literal again, and arguments with no positions left read none.
:::

:::readable MojoGrimoire.Check.returnsRef_call MojoGrimoire.Check.returnsRef_int MojoGrimoire.Check.returnsRef_bool MojoGrimoire.Check.returnsRef_place MojoGrimoire.Check.returnsRef_unary MojoGrimoire.Check.returnsRef_binary MojoGrimoire.Check.copiedValue_place MojoGrimoire.Check.copiedValue_call MojoGrimoire.Check.copiedValue_int MojoGrimoire.Check.copiedValue_bool MojoGrimoire.Check.copiedValue_unary MojoGrimoire.Check.copiedValue_binary
A literal, a place and an operator return no reference, and a call returns one when its signature has an origin. Checking a place as a value copies it, a call copies what it gives when it returns a reference and no variable hides its callee, and a literal or an operator copies nothing.
:::

```pins
MojoGrimoire.Check.checkArg_place 14288373113327702945

MojoGrimoire.Check.checkArg_transfer 8301832289911875929

MojoGrimoire.Check.checkArg_operand 11478328233895203260

MojoGrimoire.Check.passExprArg_eq 6907822162624673410

MojoGrimoire.Check.passPlace_read 10893218880153698143

MojoGrimoire.Check.passPlace_owned 664215829233819377

MojoGrimoire.Check.passPlace_mutable 1711380846441675912

MojoGrimoire.Check.passIntElem_eq 15414348819966035039

MojoGrimoire.Check.locOf_eq 75473598160558202

MojoGrimoire.Check.possibleLocation_eq 13864095496172244510

MojoGrimoire.Check.locOfAs_int 10753449150742368971

MojoGrimoire.Check.locOfAs_bool 7565759335235212561

MojoGrimoire.Check.locOfAs_unary 3176820010814740407

MojoGrimoire.Check.locOfAs_binary 11900642252087861718

MojoGrimoire.Check.locOfAs_call 10799965523371954773

MojoGrimoire.Check.locationArgs_nil 11671077588072651234

MojoGrimoire.Check.locationArgs_cons_nil 17227449759623206411

MojoGrimoire.Check.locationArgs_cons 11619079541895740146

MojoGrimoire.Check.consumedArgs_nil 14738812411050509875

MojoGrimoire.Check.consumedArgs_cons 1543253580671943807

MojoGrimoire.Check.consumedArgs_of_noTransfer 10048705497304058565

MojoGrimoire.Check.changedArgs_nil 2050830753557566398

MojoGrimoire.Check.changedArgs_cons_nil 2996744963128451825

MojoGrimoire.Check.changedArgs_cons 14101174236504054239

MojoGrimoire.Check.lateLocs_place 8831032469542037442

MojoGrimoire.Check.lateLocs_call 6607261931625822044

MojoGrimoire.Check.lateLocs_int 768359317244366627

MojoGrimoire.Check.lateLocs_bool 15110104708584150288

MojoGrimoire.Check.lateLocs_unary 16285510992552896668

MojoGrimoire.Check.lateLocs_binary 12135458697253698146

MojoGrimoire.Check.locsOf_eq 12749187539379953648

MojoGrimoire.Check.recheckLocs_nil 1490678891636828949

MojoGrimoire.Check.recheckLocs_cons 9219937895210016084

MojoGrimoire.Check.recheckPlaces_eq 10218289630399912498

MojoGrimoire.Check.recheckLiterals_cons 5667608652864711952

MojoGrimoire.Check.recheckLiterals_cons_nil 382681662111894924

MojoGrimoire.Check.recheckLiterals_nil 13190522367068596042

MojoGrimoire.Check.returnsRef_call 11881012280577735981

MojoGrimoire.Check.returnsRef_int 9783875998806991087

MojoGrimoire.Check.returnsRef_bool 11532716396221856419

MojoGrimoire.Check.returnsRef_place 15111206296218885760

MojoGrimoire.Check.returnsRef_unary 16817764966814282149

MojoGrimoire.Check.returnsRef_binary 11726805543963052008

MojoGrimoire.Check.copiedValue_place 3019755698468426115

MojoGrimoire.Check.copiedValue_call 13649049183818409106

MojoGrimoire.Check.copiedValue_int 2868794398325046741

MojoGrimoire.Check.copiedValue_bool 5362994117304080470

MojoGrimoire.Check.copiedValue_unary 14171660397649686938

MojoGrimoire.Check.copiedValue_binary 15532317334511071638
```
