## An unused import of a file with a syntax error

A function inside `main` that nothing calls may hold `from middle import f`, where nothing uses `f`, and the
signature of `f` may name a type of a third file. The compiler does not read that third file. The specification does, and
reports a syntax error in it. The example would need three files
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
