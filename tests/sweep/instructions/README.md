# Feature: instructions of the processor

A feature of the rule loop (#1947)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`llvm_intrinsic[name, R](args)`, which runs one instruction, and
`_RegisterPackType[A, B]`, the type of a result in two registers. How such a
call is written and what the compiler checks of it before the build is asked is
in [build-questions](../build-questions/README.md#machine-instructions).
Marks and jumps are in [jumps](../jumps/README.md).

In one sentence: an instruction is a function of the bits of its arguments, so
ordinary code can say what it gives.

## Rule

1. **The name** is a constant string, a parameter too (`name_param`,
   `n_param`). The types that LLVM puts at its end change nothing: `llvm.ctpop`
   and `llvm.ctpop.i32` are the same, whatever the arguments are (`sfx_*`).
2. **Types are machine types.** An instruction sees the width of a lane and the
   number of lanes, not a sign: `Int`, `Int64` and `UInt64` are the same
   (`overflow_8`, `lanes`). A type that does not fit is an error with no class,
   only where the call is reached. So is a name that is no instruction. A
   `String`, a struct or a `Tuple` is no machine type (`a_tuple`).
   The bound that says so, `TrivialRegisterPassable`, is one that no tuple or
   optional value meets (`regs_trivial`); they are `RegisterPassable` when each
   type they hold is (`regs_ok`, `regs_no`, `regs_deep`).
   Each type that is `TrivialRegisterPassable` is `RegisterPassable` too, by a
   trait of the program as well, but not the other way around (`regs_implied`,
   `regs_inherited`, `regs_not_back`), with the same rules for its copies, fields
   and end (`regs_inherited_copy`, `regs_inherited_field`,
   `regs_inherited_end`). `DType` and vectors are both, and `ArcPointer` is
   `RegisterPassable` whatever it holds (`regs_dtype`, `regs_library`,
   `regs_arc_field`).
3. **By lane.** On vectors an instruction works on each lane by itself
   (`lanes`), but `llvm.vector.reduce.*` makes one of all lanes (`reductions`).
4. **Each processor has the general ones**, whose names do not start with
   `llvm.x86`. They also run at compile time. An instruction of one processor
   does not: `failedEvaluation` (`comptime_addc`, `ct_movmsk`).
5. **Two results.** `llvm.x86.addcarry.64` and the `*.with.overflow` give a
   `_RegisterPackType[A, B]`, from `std.sys.intrinsics` (`pack_noimp`):
   - `r[0]` and `r[1]` read it. They cannot be assigned or passed to a `mut`
     parameter: `immutablePlace` (`pack_set`, `pack_ref`).
   - Another index gives a value of a type that nothing accepts:
     `notPrintable` (`pack_idx2`, `pack_neg`), a variable of `comptime for` too
     (`pack_ctidx`). An index known only at run time is `valueAsType`
     (`pack_dynidx`).
   - It is `TrivialRegisterPassable`, so it is copied and may be a field, a
     parameter or a result (`pack_field`, `pack_fn`), and its parts must be too
     (`pack_string`).
   - Nobody else makes one (`pack_make`, `pack_make2`), and it has no `==`, no `len`, no text
     and no unpacking (`pack_eq`, `pack_len`, `pack_print`, `pack_unpack`).

## What each gives

`w` is the width of a lane.

| Instruction | Result |
|---|---|
| `ctpop(x)` | the number of bits that are set |
| `ctlz(x, u)`, `cttz(x, u)` | the zeros above the highest, or below the lowest, set bit; `w` for 0 |
| `bitreverse(x)`, `bswap(x)` | the bits, or the bytes, in the other order; no `bswap` of 8 bits |
| `fshl(x, y, n)`, `fshr(x, y, n)` | the upper half of `x:y` shifted left, the lower half shifted right, by `n % w` |
| `uadd.sat`, `usub.sat`, `sadd.sat`, `ssub.sat` | sum or difference, held at the least or greatest number |
| `umax`, `umin`, `smax`, `smin`, `abs(x, u)` | as named; `abs` of the least number is itself |
| `{u,s}{add,sub,mul}.with.overflow` | the wrapped result, and whether it is not exact |
| `vector.reduce.{add,mul,and,or,umax,umin,smax,smin}` | one lane |
| `floor`, `ceil`, `trunc`, `sqrt`, `fabs`, `copysign(x, y)`, `fma(x, y, z)`, `fmuladd(x, y, z)` | on floating-point lanes, as named; both of the last round once |
| `roundeven`, `rint`, `nearbyint`, `round` | the nearest whole number; of two, the even one, but for `round` the one further from zero |
| `minnum(x, y)`, `maxnum(x, y)` | as named; the other argument for a NaN |
| `minimum(x, y)`, `maximum(x, y)` | as named; NaN if either is one, and `-0.0` is less than `0.0` |
| `expect(x, y)`, `donothing()` | `x`; nothing |
| `x86.addcarry.{32,64}(c, x, y)` | the carry and the low word of `x + y + 1`, or of `x + y` if `c` is 0 |
| `x86.subborrow.{32,64}(c, x, y)` | the borrow and the low word of `x - y - 1`, or of `x - y` if `c` is 0 |
| `x86.sse.movmsk.ps`, `x86.sse2.movmsk.pd`, `x86.sse2.pmovmskb.128` | the top bit of each lane, the first lowest |
| `x86.sse2.pmadd.wd` | products of 16-bit lanes, added in pairs |
| `x86.sse2.pause()` | nothing |

`u` says whether an input without an answer may give anything. Here it was
`False`, or the input had an answer.

The programs `all1_8`, `all2_8`, `all3_8` and `overflow_8` run the general ones on
the edge values of 8 bits. The same programs for 16, 32 and 64 bits were
compared once on 2026-12-24 and agree; their output is too long to keep.
`fl_lanes` runs those on floating-point numbers on their edge values, and the general
ones on a `Bool`, which is a number of one bit. `ovf_lanes` has the overflow
results of vectors, one lane for each.

## Left out

- Instructions on floating-point numbers other than those of the table.
- What a plain x86-64 processor lacks, such as `llvm.x86.ssse3.pshuf.b.128`.
  Programs ask for the feature first
  ([build-questions](../build-questions/README.md), point 9).
- `inlined_assembly`.

The model stops at each of these as outside the subset, where it is reached.

## Probes

`all*`, `lanes`, `reductions`, `*_lanes`: many values; `g_*`: general ones; `pack_*`: the
type of two results; `a_*`: types of arguments; `use_*`: how a real program
uses them, with a portable branch beside.
