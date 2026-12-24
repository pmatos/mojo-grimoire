# Members, receivers and subscripts as places: the probes

The probes behind the rule of the [README](README.md).

Most probes share their declarations: `NAME.cases.json` lists the body of
`main` of each, and `NAME.template` the rest. `T` prints when it is made,
copied (a copy adds 100 to its number) and destroyed; `H` holds two of
them and an `Int`. `mk`, `mkh`, `ml`, `mr` make a `T`, an `H`, a list and a
struct with a subscript. `rd`, `va`, `mu`, `rf` take a read, `var`, `mut`
and `ref` parameter.

- `f_TY_DEST`: `mkh(1).t` given to each destination: `rd`, `mu`, `va`,
  `rf`, `vb` a `var`, `rb` a `ref`, `as` an assignment, `li` a list
  literal, `fw` a `@fieldwise_init`, `ret` a `return`, `di` `_ =`, `st` a
  statement. `T` at the end adds `^`. `TY` is `T`, `M` (`Movable`), `C`
  (`Copyable`), `Q` (register-passable), `I` (one `Int`), `TW` and `MW`
  (`H` has a destructor of its own).
- `b_BASE_USE`: other values and places instead of `mkh(1)`;
  `m_BASE_METHOD`: each kind of method, a field read and stores on each
  kind of receiver.
- `d_*`, `t_*`, `q_*`: temporaries in statements, conditions, loops,
  `try`, returns and references, and other mixes; `e_*`: errors.
- `s_*`: lists, `Int`, `String` and literals as the value; `r_*`: a
  subscript of a value.
- `n_*`: members named on the struct; `x_*`: `__init__` and `__deinit__`
  by name; `o_*`: `out` parameters; `l_*`: `len` of a struct; `c_*`:
  slices.
- `iNNN*`: the programs of the folded issues.

The probes of points 4 and 5, `k_*`, `p_*` but for `p_noget*`, `w_*`,
`*_late_*` and `i198_*`, are in [struct-subscripts](../struct-subscripts/README.md).
