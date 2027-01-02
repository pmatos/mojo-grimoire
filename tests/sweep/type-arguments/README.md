# Type arguments that name an origin

A part of the feature *pointers and origins* (#1822), whose README is in
[pointers](../pointers/README.md). A type parameter `T` may stand for the type of a
pointer, of a view, or of a struct that holds one. Such a type names variables of
the caller, which the generic function cannot name.

## Rule

1. **A function** (`f_g_*`). A call `g(p)` with `p: Pointer[Int, origin_of(a)]` does what it does
   when `g` is written with an origin parameter in the place of the origin in `T`:

   ```mojo
   def g[T: Copyable](x: T) -> T                              # as written
   def g[o: Origin](x: Pointer[Int, o]) -> Pointer[Int, o]    # what a call does
   ```

   145 programs were run in both forms, and gave the same result. (The hand-written `B[o: Origin]`
   cannot hold another `B`, `f_s_*_nes`.) So the pointer
   that `g` returns points into `a`: `a` lives until its last use, a move of `a` ends it, and a
   change of the list under a view does too.
2. **Two parameters of one `T`** have one origin. The first argument decides it, and
   `h(Pointer(to=a), Pointer(to=b))` is `typeMismatch` (`f_h_two_*`, `f_h_eq_*`).
3. **An argument in brackets** gives the origin (`m_exp_*`): with `f[Pointer[Int, origin_of(b)]]` a
   pointer to `a` is `typeMismatch`, and `origin_of(a, b)` takes one to either. The place may be one that only the
   type of the result names, as in `f[Optional[Pointer[Int, origin_of(h)]]]()` (`*_result_only`): the model is
   behind there (#2501).
4. **Exclusive use** is that of a pointer argument (`m_exc_*`): `f(Pointer(to=a), a)` with a second
   parameter `mut y` is `argumentExclusivity`.
5. **A struct** `B[T]` at such a type is a struct with an origin parameter (`s_*`, `f_s_*`): a
   `B[Pointer[Int, origin_of(a)]]` keeps `a` alive, and dies as a struct that holds a pointer does.
   Its methods, static methods, `Self` and `B[Self.T]` have that origin. Origins that the
   struct declares itself come first. `B[type_of(v)]` has the origin of the view or the pointer
   `v`, also when `v` is written out, as in `type_of(Span(a))`, or is an element of a
   tuple (`s_st_s`, `origin1_*`).
6. **The traits** of a pointer do not depend on what it points to (`tp_*`, `ti_*`), and
   those of a view depend on its elements (`ts_*`, `tx_*`).

   | Type | Traits, beside `AnyType`, `Movable`, `Copyable`, `ImplicitlyCopyable`, `Deinitable`, `RegisterPassable`, `TrivialRegisterPassable` |
   |---|---|
   | `Pointer[T, o]` | `Writable`, `Equatable`, `Comparable`, `Intable` |
   | `Span[T, o]` | `Boolable`, `Sized`, `Defaultable`, `Iterable`; `Writable`, `Equatable`, `Hashable` and `KeyElement` if `T` has them |
   | `StringSpan[o]` | `Writable`, `Equatable`, `Hashable`, `KeyElement`, `Boolable`, `Defaultable` |

   Any other trait of the 22 that were tried is `typeMismatch`.

## Probes

- `f_`: functions and small structs. `f_g_BODY_TYPE_USE`: `BODY` is `cp` (copies its parameter),
  `im` (returns it, `ImplicitlyCopyable`), `lo` (copies it to a local variable), `mv` (takes it with
  `var`), `pr` (returns one of two parameters of the type `T`) and `rf` (returns a reference). `TYPE` is
  `p` a pointer, `i` one that only reads, `v` a struct with a pointer, `s` a `Span` and `w` a struct with a
  `Span`. `USE` is `use` after a change of the variable, `mov` and `mb` after a move of it, `bt` with a
  second call for another variable, `set` with a write to the reference, and `tmp` in one
  expression. `f_h_*`: one question each. `f_d_*`: when the values die.
- `tp_`, `ti_`, `ts_`, `tx_`: the traits of `Pointer`, of one that only reads, of `Span` and of
  `StringSpan`. The last letters are what a pointer points to or a view holds: `i` for `Int`, `t` for
  a struct that is only `Copyable`, `l` for a list, `ln` for a list of lists, `s` for a `String`.
- `m_`: other forms in a function: results that are lists (`lst`), tuples (`tup`), optional values
  (`opt`), generic calls in generic functions (`nst`, `nse`, `nsm`), two type parameters (`two`, `tw1`).
- `s_`: generic structs and their methods.
- `o_two_*`: a struct with two origins of its own. A read of one pointer uses the whole struct, so the
  target of the other must still have a value.
- `lt_*`, `sz_*`: arguments of a wrong kind or number in the brackets of the library's types
  ([fixed-arrays](../fixed-arrays/README.md), rule 12b).
- `ob_`: brackets after a struct of the program that takes no parameters.

Behind are `B[_]` as the type of a parameter,
`f[Span[Int, origin_of(a)]](…)`, a variable with a view for `mut x: T`, a list of texts for
`xs: List[T]`, one argument too many after `StaticTuple[Int, 2]` or `IndexList[DType.int32]` and an
unknown name before one (`sz_c7` to `sz_c9`, #2501), and `type_of(…)` in brackets, which is the
feature of #1946.
