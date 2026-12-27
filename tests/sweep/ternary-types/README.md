# Conditional expressions: the type of the result

The probes of rule 2 of [ternary](../ternary/README.md) (#1753), in a folder
of their own because the list of one folder would pass the size limit. The
rule, the names of the probes and the state of the model are described there.

- `tw_A_B`: the type of a conditional with arms of kinds A and B when nothing
  is expected.
- `te_E_A_B`: the same arms stored in a variable of type E.
- `lt_*`: two literals of one kind, equal or not, where a type is expected
  and where none is.
- `st_*`: a conditional that is stored through a subscript, by a setter of a
  struct, of a vector or of a `Dict`, also as one of `x, s[1] = 3, 4` (`st_unpacked`).
- `su_*`: a pattern that assigns subscripts of a struct with a setter. The tuple on the right has
  the types that the getters give, so its literals take them, and each element is then passed to the
  setter, which converts nothing more (`su_a1`, `su_a2`).
- `la_*`: a list literal in an arm beside a value of another type.
- `tr_SEED_N`: random nestings of these.
