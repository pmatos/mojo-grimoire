# Origins that name no parameter

An undeclared name in an origin, such as `b` in
`def sr(a: Int) -> ref [b, a] Int`, is `unknownVariable` in the compiler.
The specification reports `invalidOrigin`
([#440](https://github.com/pmatos/mojo-grimoire/issues/440)).
