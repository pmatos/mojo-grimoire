## The first body to need `Strategy`

A program of several files that tests properties may be valid or not by the order in which its bodies
are looked at: a file sees the method `strategy` of `Int8` once an earlier body has taken `Strategy` from
`std.testing.prop`. Where a file is first read through another imported file and methods of structs are
among these bodies, the order of the specification is not exactly that of the compiler. So it rejects some valid programs
as `unknownAttribute`, and accepts some that the compiler rejects for that reason. A file that has
`from std.testing.prop.strategy import *` always sees the method. The example would need three files
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
