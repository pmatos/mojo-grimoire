## A one-element literal passed `mut` to a getter

The compiler rejects `r[[k]]` when the getter takes its index `mut`, as the
literal is a temporary. The specification accepts it, and the getter
changes `k`
([#1464](https://github.com/pmatos/mojo-grimoire/issues/1464)).
