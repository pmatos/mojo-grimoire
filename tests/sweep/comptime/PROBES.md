# Compile-time code: the probes

The probes of the compile-time feature ([README.md](README.md)), by
prefix.

`NAME.cases.json` lists the programs, and `NAME.template` what they share.

- `const_`, `lit_`: constants and their types; `eval_`: how one is computed;
  `decl_`: constants of structs and traits, with parameters, and the forms of
  a public program, Lojok; `dyn_`: what is no constant.
- `use_`: a constant used at run time. `made_`: when it is made and dies.
  There `A` and `B` stand for constants, `t` for the result of a call, `v`
  for a variable and `x` for an element of a list, in the order of the text.
  `lc_`: loops over a constant list.
- `up_`, `uq_`: patterns of constants. `lp_`: constants with parameters in a block.
  `sh_`: shifts by any count. `il_`: `comptime` statements within a line.
- `ks_`: a subscript of a constant, and of a variable of the same type.
- `cu_`: constants of structs in use, found by generated programs with complex numbers (#2507).
  `cf_`: constants whose computation fails.
- `reach_`: which code is reached, and the first error; `reach_late_`: after a
  `return` in a chosen branch; `reach_unread_`: parameters that nothing reads.
- `al_n_`: computed lengths of arrays.
- `run_c_`, `run_sys_`: C functions and other surroundings of a run at compile
  time. `run_fn_`: calls of function values there. `run_d_`: default values
  that fail.
