# D-0035 in detail: a span converted from a call result beside a `mut` argument

[The D-0035 ruling](decision-log.md#d-0035-a-span-converted-from-a-call-result-beside-a-mut-argument-provisional)
checks a `mut` argument against a `StringSpan` converted from a call
result by the origin of that result, as the compiler checks the span of
a named place.

## Summary

- Date: 2026-12-18
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `ownership/span_from_call_iadd`, `_iadd_method`,
  `_iadd_bound`, `_iadd_part` and `_iadd_element`, which `known.json`
  lists under D-0035. `ownership/span_from_call_plain_string` and
  `_by_name` agree with the compiler.
- Compiler: `String.__iadd__` is declared
  `__iadd__(mut self, other: StringSpan)`. The compiler does not check
  the `mut` argument against a span converted from a call result, or
  from a reference bound to one. It accepts `s.v.t += s.wt()`, where
  `wt` returns `self.v.t`, and prints what appending a copy would print.
- Model: the right operand of a String `+=` is read, and its origin is
  checked against the String that `+=` changes. Each program above is
  rejected (`argumentExclusivity`).
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/1628)
  on 2026-12-18 (#1628), provisional.
- Decision and rationale: the compiler rejects the same aliasing in the
  two forms next to this one. It checks the span of a named place,
  `s.v.t += s.v.t`, and a plain `String` that a call returns,
  `k(s.v.t, s.wt())` with `k(mut a: String, b: String)`. Only the
  combination of a span and a call result is not checked.
- Upstream report: [draft](compiler-bugs/d0035.json) awaiting the human.

## The programs

Each program has a struct `S` with a list `ts` of two Strings, `1` and
`2`, and a field `v` whose String `t` holds `3`. Its methods return
references into `self`: `wt` returns `self.v.t`, `wv` returns `self.v`
and `wts` returns `self.ts`. Each program prints `s.ts[0]`, `s.ts[1]`
and `s.v.t`.

| Program | Statement | Compiler | Model |
| --- | --- | --- | --- |
| `span_from_call_iadd` | `s.v.t += s.wt()` | `1 2 33` | rejected |
| `span_from_call_iadd_method` | `s.v.t.__iadd__(s.wt())` | `1 2 33` | rejected |
| `span_from_call_iadd_bound` | `ref r = s.wt()`, then `s.v.t += r` | `1 2 33` | rejected |
| `span_from_call_iadd_part` | `s.ts[0] += s.wv().t` | `13 2 3` | rejected |
| `span_from_call_iadd_element` | `s.ts[0] += s.wts()[0]` | `11 2 3` | rejected |
| `span_from_call_plain_string` | `k(s.v.t, s.wt())` | rejected | rejected |
| `span_from_call_by_name` | `s.v.t += s.v.t` | rejected | rejected |

The results are the same at the default level and with `-O0`.

The last two programs reach the same rule in other ways, and both are
rejected: "aliasing values passed mutably to 'a' argument and passed
immutably to 'b' argument", and the same for `'self'` and `'other'`.

`span_from_call_iadd_part` and `span_from_call_iadd_element` also depart
under D-0033 and D-0034. With a plain `String` parameter,
`k(s.ts[0], s.wv().t)` and `k(s.ts[0], s.wts()[0])` are accepted too,
since the compiler takes `s.wv().t` and `s.wts()[0]` by name. A fixed
compiler would need both fixes to reject them.

## Evidence

Probes on the pin, with `ks(mut a: String, b: StringSlice)` and a method
`puts(mut self, b: StringSlice)` beside `k` and a method
`put(mut self, b: String)`. `StringSlice` is the deprecated name of
`StringSpan`.

| Statement | Compiler |
| --- | --- |
| `k(s.v.t, s.wt())`, `s.v.put(s.wt())` | rejected |
| `ks(s.v.t, s.wt())`, `s.v.puts(s.wt())` | accepted |
| `ks(s.v.t, s.v.t)`, `s.v.puts(s.v.t)` | rejected |
| `ref r = s.wt()`, then `k(s.v.t, r)` | rejected |
| `ref r = s.wt()`, then `ks(s.v.t, r)` | accepted |

The cause is the conversion to a span, not the method receiver: a free
function with a span parameter is accepted, and a method with a `String`
parameter is rejected. The model does not read `StringSlice` or
`StringSpan`, so these probes are not suite programs.

No program shows wrong output. With strings of 62 characters, at the
default level and with `-O0`, each accepted program prints what
appending a copy would print. The ruling rests on the rule that the
compiler applies to the neighbouring forms, not on an observed effect.

## The question

#1628 first asked whether the compiler skips the check for a method's
`mut` receiver, and the human ruled that a compiler bug on 2026-12-18.
The probes above then showed that the conversion is the cause. The human
ruled the same way on the corrected question the same day.
