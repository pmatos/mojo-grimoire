# Feature: names of the library

A feature of the rule loop (#2079)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): which
module of the library offers which name, and small functions and types of the
library that public programs use and no other feature has. The functions of
`std.utils.numerics` are in [numerics](../numerics/README.md).

## Rule

This rule explains the recorded result of every probe in this folder.

1. **Imports.** A name can be imported from the module that declares it, from
   the package above it if that passes it on, and from any module whose own
   file imports it, since an import is passed on
   ([modules](../modules/README.md), point 5). So `sort` comes from
   `std.builtin.sort`, `List` from `std.collections`, from
   `std.collections.list` and from `std.os.os`. `im_all_*` import each name
   that the model knows from each of the 124 modules that have it, 585 pairs in
   all; every other pair is an error, with no class (`no_*`).
   - It is the same thing wherever it comes from (`im_sort`, `im_value`,
     `im_through`, `im_set_other`, `im_set_bool`). So importing a name of the
     prelude changes nothing, but the file may not declare it again (`im_clash`,
     `im_clash_struct`).
   - `from M import X as Y` makes `Y` a name for it (`im_as`, `im_as_type`).
     A function may hold the import (`im_local`, `im_main_import`), and
     `from M import *` brings all of them, after the file's own (`im_star_math`,
     `im_star_own`, `im_star_prelude`).
   - `from std import math` and `from std.builtin import sort` bring a module
     (`im_module_from`, `im_module_sort`), which cannot be called
     (`im_module_sort_call`).
2. **`debug_assert(c, *messages)`** is in the prelude, and off in an ordinary
   build. It evaluates and destroys all its arguments, as any call does, and
   does nothing (`da_plain`, `da_effect`, `da_deaths`, `da_raises`,
   `da_msg_string`). The checker takes nothing from it (`da_flow`, `da_init`).
   - `debug_assert[assert_mode="safe"]` is on (`da_safe_ok`). The mode is a
     constant, `none` or `safe`, by position too (`da_mode_pos`,
     `da_mode_bad`, `da_mode_var`).
   - `c` is a `Bool` or a function that gives one, called only when the assert
     is on (`da_closure`, `da_fn_safe`, `da_fn_type`). Nothing converts to it: a number, a list or a text
     is `noMatchingInit` (`da_type`, `da_list`, `da_str`). The messages are
     `Writable` (`da_msg_bad`), also a t-string (`da_tstring`). There are keywords `cond` and `location`
     (`da_kw`, `da_kw2`, `da_loc`).
   - It works at compile time (`da_const`, `da_const_safe`), where one that
     fails is `failedEvaluation` (`da_const_safe_bad`). It may be declared
     again (`da_shadow`).
3. **`breakpoint()`** in a branch that is not taken does nothing (`br_reach`,
   `br_arg`).
4. **`global_constant[c]()`** (`std.builtin.globals`) is a read-only reference
   to the constant `c`, which lives for ever (`gc_basic`, `gc_int`,
   `gc_param`, `gc_named`). It is used as any reference: an element, a field, a
   loop, an argument, a `ref` variable or a `ref` result (`gc_loop`,
   `gc_struct`, `gc_arg`, `gc_span`, `gc_return`, `gc_nested`, `gc_tuple`,
   `gc_literal`), at compile time too (`gc_comptime`). It cannot be changed
   (`gc_write`, `gc_write2`) and is copied only as its type allows (`gc_copy`,
   `gc_implicit`). A constant index outside of it is an error (`gc_oob`).
   - The type must be `Copyable`, with a copy and a death that do nothing:
     a `List`, a `String` or a struct with a `__deinit__` is
     `violatedConstraint` (`gc_list`, `gc_string`, `gc_struct_deinit`), and a
     type that is not `Copyable` is `typeMismatch` (`gc_struct_nocopy`).
5. **`source_location()`** (`std.reflection`) is the place of the opening
   parenthesis of that call, a `SourceLocation` with `line()`, `column()`,
   both from 1, and `file_name()` (`lo_line`, `lo_loop`, `lo_raise`, `lo_file`).
   - It is written `FILE:LINE:COLUMN`; `l.prefix(m)` is the text
     `At FILE:LINE:COLUMN: m` (`lo_file`, `lo_ctor`). `SourceLocation(line,
     col, file_name)` makes one (`lo_ctor`, `lo_ctor_kw`, `lo_fields`,
     `lo_repr`). It is copied implicitly (`lo_type`) and has no `==` (`lo_eq`).
   - `call_location()` in a function with `@inline(.always)` is the place of
     the call of that function, and `call_location[inline_count=2]()` of the
     call around that (`lo_call`, `lo_call2`, `lo_inline2`, `lo_method`).
   - In a constant or a default value there is no place: line 0, column 0 and
     the file `<unknown location in parameter context>` (`lo_comptime`,
     `lo_comptime2`, `lo_default`, `lo_default2`, `lo_default3`).
6. **`get_function_name[f]()`** (`std.reflection`) is the name of `f` as it is
   declared, with no struct before it and no brackets after it (`fn_name`,
   `fn_name_generic`, `fn_name_method`), also through a parameter that holds
   `f` (`fn_name_param`, `fn_name_infer`), whatever type that parameter has (`fi_*`). Where it
   holds no function the instance fails (`fi_number`). A name with overloads is
   `ambiguousCall` (`fn_name_overload`).
7. **`Endian`** (`std.sys`) is an `enum` with the cases `big` and `little`,
   and `Endian.native()` is `little` here (`en_native`, `en_info`, `en_match`,
   `en_comptime`). It is written `Endian.big` (`en_cases`), can be compared and
   be a key (`en_hash`), and is no number (`en_int`). `x.as_bytes[endian=e]()`
   and `T.from_bytes[endian=e](bytes)` of a number take it, with the native
   order as the default (`en_bytes`, `en_bytes2`, `en_from`), and so do they of a
   vector, lane by lane (`en_lanes`).
   - The order has its name only (`en_pos`). It is a constant or a parameter
     (`en_param`, `en_param_const`) of the type `Endian` (`en_param_bad`).
   - The greatest byte first is for integers only: `violatedConstraint` for a
     float (`en_generic`, `en_generic_float`, `en_float_big`,
     `en_float_from_big`), whose bytes in the native order are fine
     (`en_float_little`, `en_float_from`).
   - `from_bytes` takes as many bytes as the type has, `violatedConstraint`
     otherwise (`en_from_short`). A `Bool` has no `as_bytes` (`en_bool`).
8. **`platform_map`**, `get_defined_string`, `get_defined_dtype`,
   `optimization_level`, `debug_level` and `sanitize_address` follow
   [build-questions](../build-questions/README.md). Here:
   - `platform_map[what, linux=a, macos=b]()` is `a`, whatever `b` is, but both
     have one type (`pm_basic`, `pm_types`, `pm_struct`, `pm_mixed`). `what` may
     be left out or named `operation` (`pm_op`), the others need their names
     (`pm_pos`). A missing `macos` is fine, a missing `linux` is
     `violatedConstraint` (`pm_only`, `pm_none`).
   - `debug_level` is written `none`, which is its member `level`, and is no
     text (`op_level`, `op_level2`, `op_level3`).
9. `is_trivially_copyable[T]`, `is_trivially_movable[T]` and
   `is_trivially_deinitable[T]` (`std.traits`) are constants without a call
   (`op_triv`, `tr_direct`, `tr_call`, `tr_call_value`), of the type `Bool`, which
   any place for a constant takes (`tr_value`, `tr_const`, `tr_branch`, `tr_param`,
   `tr_where*`). Each holds when `T` has the trait and its values are copied, moved or
   destroyed by their bits alone, in all their parts (`tr_structs`, `tr_library`,
   `tr_holders`). So a type that is not `Copyable` is not trivially copyable, though its
   flag `__unsafe_is_trivially_copyable` is no member then.

10. `from std.testing import *` and `from std.math import *` bring the public
    names of the module (`star_*`), as
    [modules](../modules/README.md) says for any file.

11. **Types that every file has and few programs name** (`nt_*`).
    - `AddressSpace(n)` is made of an `Int`, and from no other value nor by
      itself. `GENERIC`, `GLOBAL`, `SHARED`, `CONSTANT` and `LOCAL`, also in small
      letters, are 0, 1, 3, 4 and 5. It is written `AddressSpace.generic`, or
      `AddressSpace(9)` for a number without a name, can be compared by
      `==` alone, and `Int(a)` is its number. `value()` is an `SIMDLength`. Any
      other member is `violatedConstraint` (`nt_as_*`).
    - `SIMDLength` is a number of lanes (`nt_sl_*`), whose rule is in
      [vector-lengths](../vector-lengths/README.md).
    - `CallingConvention` is made from a text that names one, also without a call,
      and can be compared (`nt_cc_*`). `RawFileDescriptor(n)` holds the number of a
      file and shows nothing of it (`nt_fd_*`), and `OriginSet` can only be named
      (`nt_os_*`).
12. **The full name of a type of the library** that reflection gives names the module that declares
    it, not one that offers it: `Level` of `std.logger` is `std.logger.logger.Level` (`tn_*`).

## Not recorded

| What | Result |
| --- | --- |
| a `debug_assert[assert_mode="safe"]` that fails | `At: FILE:LINE:COLUMN: Assert Error: message` with the full path of the file and the messages written together, then an illegal instruction and a dump of the stack (#172) |
| `breakpoint()` that is reached | the program stops |
| `call_location()` in a function without `@inline(.always)` | its own line at `-O0`, the line of a caller at `-O3` |
| `Process.run` of `std.os.process`, `std.subprocess.run` | start another program of the machine, so they stay outside the model |
| `getpid` | neither `std.os` nor `std.os.process` has this name |
| `platform_map` from `std.sys`, `is_big_endian`, `is_debug_build` from `std.sys` | there are no such names; the message has no class |

`fn_name_int` and `op_string3` are recorded without a class, a failed
instantiation with no reason
([build-questions](../build-questions/README.md#errors-with-no-class)).
