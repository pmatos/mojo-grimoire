# Old values replaced by an assignment

Some orders of an assignment's old value differ: one read through an
alias, as in `ref r = a; a = first(r, b)`, one copied into a `var`
parameter, and a field of `self` in `__init__` beside a temporary
([#453](https://github.com/pmatos/mojo-grimoire/issues/453)).
