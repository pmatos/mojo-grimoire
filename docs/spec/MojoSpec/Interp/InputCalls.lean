import VersoManual
import MojoGrimoire.Interp.InputCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Files, input and arguments" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.onFile MojoGrimoire.Interp.lookAt MojoGrimoire.Interp.looking MojoGrimoire.Interp.changing
*Definition: an operation that can fail.* An operation on the surroundings
gives its result. Its error is raised as an `Error` whose text starts with the
name of the operation.
:::

:::readable MojoGrimoire.Interp.makeParents MojoGrimoire.Interp.openFile
*Rule: opening a file.* A text that is no mode raises first, before the file is
looked for. A mode that can make the file first makes the directories on the way
to it that are missing. That raises when a file stands where a directory is
needed. Then the file is opened.
:::

:::readable MojoGrimoire.Interp.makeAll MojoGrimoire.Interp.removeParents
*Rule: directories one in the other.* To make a directory with those on the way
to it, the missing ones are made first, and an error there shows only in the
last step. Only the last directory gets the rights that the call names. One that is there already is an error unless the call allows it. To
remove the directories around a path, the inner ones go first, and the first
that cannot be removed ends it without an error.
:::

:::readable MojoGrimoire.Interp.readBytes MojoGrimoire.Interp.seekFrom
*Rule: reading and moving.* A read gives at most as many bytes as it asks for,
or all that are left for a negative number, and moves the position on. A move
sets the position to an offset from the start (0), from the position (1) or from
the end (2). A result before the start raises, and so does another
number, but for 3 and 4, which are outside the subset: their meaning depends
on the system.
:::

:::readable MojoGrimoire.Interp.writeText MojoGrimoire.Interp.writeBytes MojoGrimoire.Interp.failedWrite MojoGrimoire.Interp.Value.byteArray
*Rule: writing.* What is written to the standard output is printed, in order with
what `print` prints. What is written to the standard error output is kept
apart, and is lost at compile time. What a program writes with `write` to a file that it
opened only to read is lost, and nothing is raised. With `write_all` it raises an error, and with
`write_bytes` or `write_string` the program ends, which is outside the subset. Bytes for one
of the outputs must be valid UTF-8 here.
:::

:::readable MojoGrimoire.Interp.inputLine
*Rule: reading a line.* A line of standard input is given without its line feed.
A carriage return stays. The last line needs no line feed. With nothing left to
read the call raises an `Error` with the text `EOF`. A line that is not valid
UTF-8 is outside the subset.
:::

:::readable MojoGrimoire.Interp.realPath MojoGrimoire.Interp.inputResult MojoGrimoire.Interp.Value.whole?
*Definition: the value of a call on the surroundings.* The text of a file must
be valid UTF-8, or the read raises, with the position already moved on. A
path gives its forms and parts as texts. A
prompt is printed before the line is read, so it is printed too when there is no
line. The number and the parts of an error come from its text. What is known of a file comes as three numbers. What a library function
does that has no meaning here is outside the subset.
:::

```pins
MojoGrimoire.Interp.onFile 14683961012190050664

MojoGrimoire.Interp.lookAt 3968520105428042407

MojoGrimoire.Interp.looking 3870008994306738558

MojoGrimoire.Interp.changing 7761689500286738548

MojoGrimoire.Interp.makeParents 3438253382668974968

MojoGrimoire.Interp.openFile 12330366256816406531

MojoGrimoire.Interp.makeAll 6659309005046014233

MojoGrimoire.Interp.removeParents 10247376716745498350

MojoGrimoire.Interp.readBytes 15935822166934749630

MojoGrimoire.Interp.seekFrom 13532178605413533755

MojoGrimoire.Interp.writeText 10929985735030661056

MojoGrimoire.Interp.inputLine 6845825747945579981

MojoGrimoire.Interp.inputResult 18306719903364723223

MojoGrimoire.Interp.Value.whole? 3388346631579614053

MojoGrimoire.Interp.realPath 5879569495572534302

MojoGrimoire.Interp.writeBytes 15482882647873904954

MojoGrimoire.Interp.failedWrite 10948747862488036951

MojoGrimoire.Interp.Value.byteArray 11732837111456751290
```
