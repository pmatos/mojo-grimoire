# D-0035 in detail: a span converted from a call result beside a `mut` argument

[The D-0035 ruling](decision-log.md#d-0035-a-span-converted-from-a-call-result-beside-a-mut-argument-provisional)
checks a `mut` argument against a `StringSpan` converted from a call
result by the origin of that result, as the compiler checks a plain
`String` that a call returns.

## Summary

- Date: 2026-12-18
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `ownership/span_from_call_iadd`, `_iadd_method`,
  `_iadd_bound`, `_iadd_free`, `_iadd_part` and `_iadd_element`, which
  `known.json` lists under D-0035. `ownership/span_from_call_plain_string`,
  `_by_name` and `_same_origin` agree with the compiler.
- Compiler: `String.__iadd__` is declared
  `__iadd__(mut self, other: StringSpan)`. The compiler does not check
  the `mut` argument against a span converted from a reference that a
  call returns, or from a reference or span bound to one, when the
  reference's origin strictly contains the argument. It accepts
  `s.v.t += s.wt()`, where `wt` returns `self.v.t` and the origin of
  `s.wt()` is all of `s`.
- Model: the right operand of a String `+=` is read, and its origin is
  checked against the String that `+=` changes. Each program above is
  rejected (`argumentExclusivity`).
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/1628)
  on 2026-12-18 (#1628), provisional.
- Decision and rationale: the compiler rejects the same aliasing in the
  forms next to this one. It checks a plain `String` that a call
  returns, `k(s.v.t, s.wt())` with `k(mut a: String, b: String)`. It
  checks a span whose origin is the argument itself, `s.v.t += s.v.t`
  and `s.v.t += same(s.v.t)`. Only a span from a call result whose
  origin is larger than the argument is not checked.
- Upstream report: [draft](compiler-bugs/d0035.json) awaiting the human.

## The programs

Each program has a struct `S` with a list `ts` of two Strings, `1` and
`2`, and a field `v` whose String `t` holds `3`. Its methods return
references into `self`: `wt` returns `self.v.t`, `wv` returns `self.v`
and `wts` returns `self.ts`. A free function `part(ref v: V) -> ref [v]
String` returns `v.t`, and `same(ref x: String) -> ref [x] String`
returns `x`. Each program prints `s.ts[0]`, `s.ts[1]` and `s.v.t`.

| Program | Statement | Compiler | Model |
| --- | --- | --- | --- |
| `span_from_call_iadd` | `s.v.t += s.wt()` | `1 2 33` | rejected |
| `span_from_call_iadd_method` | `s.v.t.__iadd__(s.wt())` | `1 2 33` | rejected |
| `span_from_call_iadd_bound` | `ref r = s.wt()`, then `s.v.t += r` | `1 2 33` | rejected |
| `span_from_call_iadd_free` | `s.v.t += part(s.v)` | `1 2 33` | rejected |
| `span_from_call_iadd_part` | `s.ts[0] += s.wv().t` | `13 2 3` | rejected |
| `span_from_call_iadd_element` | `s.ts[0] += s.wts()[0]` | `11 2 3` | rejected |
| `span_from_call_plain_string` | `k(s.v.t, s.wt())` | rejected | rejected |
| `span_from_call_by_name` | `s.v.t += s.v.t` | rejected | rejected |
| `span_from_call_same_origin` | `s.v.t += same(s.v.t)` | rejected | rejected |

The results are the same at the default level and with `-O0`. The
compiler's rejections read "aliasing values passed mutably to 'a'
argument and passed immutably to 'b' argument", or the same for
`'self'` and `'other'`.

`span_from_call_iadd_part` and `span_from_call_iadd_element` also depart
under D-0033 and D-0034. With a plain `String` parameter,
`k(s.ts[0], s.wv().t)` and `k(s.ts[0], s.wts()[0])` are accepted too,
since the compiler takes `s.wv().t` and `s.wts()[0]` by name. With those
fixes alone, the origin of the span is still all of `s`, which contains
`s.ts[0]`, so a fixed compiler needs this fix as well to reject them.

## Evidence

Probes on the pin, with `ks(mut a: String, b: StringSlice)` and a method
`puts(mut self, b: StringSlice)` beside `k` and a method
`put(mut self, b: String)`. `StringSlice` is the deprecated name of
`StringSpan`.

| Statement | Compiler |
| --- | --- |
| `k(s.v.t, s.wt())`, `s.v.put(s.wt())` | rejected |
| `ks(s.v.t, s.wt())`, `s.v.puts(s.wt())`, `ks(s.v.t, part(s.v))` | accepted |
| `ks(s.v.t, s.v.t)`, `s.v.puts(s.v.t)`, `ks(s.v.t, same(s.v.t))` | rejected |
| `ref r = s.wt()`, then `k(s.v.t, r)` | rejected |
| `ref r = s.wt()`, then `ks(s.v.t, r)` | accepted |
| `var sp: StringSlice = s.wt()`, then `ks(s.v.t, sp)` | accepted |
| `s.wt() += s.wt()` | rejected |

The cause is the conversion to a span, not the method receiver: a free
function with a span parameter is accepted, and a method with a `String`
parameter is rejected. The span is checked when the origin of the call
result is the argument itself, as in `same(s.v.t)` and `s.wt() +=
s.wt()`, and not when it is larger, as in `s.wt()` and `part(s.v)`
beside `s.v.t`. The model reads no `StringSlice` or `StringSpan`, so
these probes are not suite programs.

The String programs show no wrong output. With strings of 62 characters,
at the default level and with `-O0`, each prints what appending a copy
would print. A `Span[Int, _]` over a `List[Int]` is skipped in the same
way, and there the program reads freed memory: with
`klr(mut a: List[Int], b: Span[Int, _])`, which appends 1000 elements to
`a` and then prints `b[0]`, the call `klr(s.l, s.wl())` prints `0` where
the element is `1`. The review of #1632 found it. The model reads no
`Span`, and the ruling names `StringSpan`, so that program is evidence
in the upstream draft only.

## The question

#1628 first asked whether the compiler skips the check for a method's
`mut` receiver, and the human ruled that a compiler bug on 2026-12-18.
Probes then showed that the conversion to a span is the cause. The human
ruled the same way on the corrected question the same day.
