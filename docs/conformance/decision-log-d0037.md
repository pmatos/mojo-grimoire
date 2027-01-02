# D-0037 in detail: a list of functions as a default value or a constant

[The D-0037 ruling](decision-log.md#d-0037-a-list-of-functions-as-a-default-value-or-a-constant-provisional)
is what the model did before the entry was written.

## Summary

- Date: 2026-12-30, written down on 2027-01-02
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: none recorded, since the program crashes. The record has the reproducer.
- Compiler: builds a program with `steps: List[def(Int) thin -> Int] = [inc]` and crashes
  when it runs, at `-O0` and `-O3`. A constant `comptime L: List[…] = [inc]` does the same after
  `materialize[L]()`.
- Model: runs it, and `steps[0](1)` gives `2`.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/2504)
  on 2026-12-30 (#2504), provisional.
- Decision and rationale: an `Array`, a tuple or an `Optional` of functions
  as the default value works, and so does the same list given as an argument. A crash
  gives no result to follow.
- Upstream report: [draft](compiler-bugs/issue-2504-functions-in-constant-list.json) awaiting the human.

## The program

```mojo
def inc(x: Int) -> Int:
    return x + 1

def run(steps: List[def(Int) thin -> Int] = [inc]) -> Int:
    return steps[0](1)

def main():
    print(run())
```

The fixed compiler prints `2`. Run again on 2027-01-02: the pinned compiler builds it, and the
program aborts with `std::bad_alloc`. With an `Array` of the same functions it prints `2`.
