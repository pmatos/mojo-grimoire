# D-0015 in detail: a `while` loop that reassigns what its test reads

This page holds the programs and the evidence for
[D-0015](decision-log.md#d-0015-a-while-loop-that-reassigns-what-its-test-reads-destroys-values-twice-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-12-01
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Program: none in the suite; the reproducer is
  [below](#programs).
- Compiler: when the body assigns `a` and only the loop test reads it,
  each new value is destroyed right after the assignment and again after
  the body, at the default level and `-O0`
  ([detail](#compiler)).
- Model: destroys each value once, after the test's last read of it.
- Classification: compiler bug, ruled by the human on 2026-12-01 (#398),
  provisional.
- Decision and rationale: the fixed compiler destroys each value once, as
  the pin does when the body also reads `a`
  ([evidence](#evidence)). The model did so already.
- Upstream report: not filed; the approved draft is in
  [compiler-bugs/d0015.json](compiler-bugs/d0015.json), for the human.

## Programs

No suite program holds this shape. A suite program would need a
`known.json` entry under D-0015, since the model departs from the pin on
it; that is left to a follow-up. The programs below were run on the pin
and on the model; [compiler-bugs/d0015.json](compiler-bugs/d0015.json)
holds them in full, in the draft report.

The reproducer:

```mojo
@fieldwise_init
struct Res(Movable):
    var id: Int
    var go: Bool

    def __deinit__(deinit self):
        print("drop", self.id)

def main():
    var a = Res(1, True)
    var i = 0
    while a.go:
        a = Res(10 + i, i < 1)
        i += 1
    print("after", i)
```

## Compiler

These runs were made on 2026-12-01 with the pinned nightly
1.3.0.dev2026111905, each program built with `mojo build` with no flag,
the default, and with `-O0`. The two levels print the same.

| Program | Pin prints | Model prints |
|---|---|---|
| the reproducer | `drop 1`, `drop 10`, `drop 10`, `drop 11`, `drop 11`, `after 2` | `drop 1`, `drop 10`, `drop 11`, `after 2` |
| with `print("top", i)` first in the body, `print("assigned", 10 + i)` after the assignment, `print("end", i)` last, and `__deinit__` printing `self.go` | `drop 1 True`, `top 0`, `drop 10 True`, `assigned 10`, `end 1`, `drop 10 True`, `top 1`, `drop 11 False`, `assigned 11`, `end 2`, `drop 11 False`, `after 2` | `drop 1 True`, `top 0`, `assigned 10`, `end 1`, `drop 10 True`, `top 1`, `assigned 11`, `end 2`, `drop 11 False`, `after 2` |
| with `print("body", i, a.id)` before the assignment | `body 0 1`, `drop 1`, `body 1 10`, `drop 10`, `drop 11`, `after 2` | the same |

The pin also warns at the assignment, in the first two programs only:
"assignment to 'a' was never used; assign to '_' instead?".

So the pin destroys each value that the body assigns right after the
assignment, and again after the body, before the next iteration's body.
The loop test of the next iteration, which runs between them, reads
`a.go` from a value already destroyed; the loop stops on `go` of the
destroyed value 11. The warning suggests that the pin's analysis misses
that read.

## Evidence

The fixed compiler destroys each value once, after the loop test's last
read of it:
- a destructor that runs twice on one value cannot be intended;
- when the body also reads `a`, the pin itself destroys each value once,
  there, with no warning;
- the warning calls the assignment unused, yet the loop's run depends on
  it.

So the human ruled on 2026-12-01 that this is a compiler bug (#398): the
model keeps destroying each value once, as the fixed compiler would. The
rejected alternative was to follow the pin and destroy each value twice.
The ruling is provisional, until the human has discussed it with Modular.

The draft report, approved the same day, is stored in full in
`upstream.draft_text` of [compiler-bugs/d0015.json](compiler-bugs/d0015.json).
2026-12-01, the human, on where drafts live: "the draft should go into
the json file we keep for possible bugs, not tickets I won't look to
anymore."
