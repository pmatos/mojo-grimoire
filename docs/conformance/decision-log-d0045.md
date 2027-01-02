# D-0045 in detail: `print` with `flush=True` changes the file

[The D-0045 ruling](decision-log.md#d-0045-print-with-flushtrue-changes-the-file-provisional)
says that `flush=True` only sends out what `print` still holds, and changes
neither the position of the file nor the way in which it is written.

## Summary

- Date: 2026-12-30
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: the probes `xr_flush_*` and `xs_flush_number_one_position` of
  `tests/sweep/file-descriptors`. Those on which the model departs join the
  suite, listed in `known.json`, in the PR that changes the model.
- Compiler: `print(…, file=f, flush=True)`, where `f` is open for writing
  and not for appending, moves the position of the open file to its end and
  sets its append flag for good. It does so after the text is out, also when
  there is no text, and for every number of the open file. The number 1 is no
  exception when it is such a file, with no `file=`.
- Model: `flush=True` leaves the position and the append flag alone. Nothing is
  held back once the text is out, so it changes nothing. The model follows the
  compiler until the PR after this entry.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/2509)
  on 2026-12-30 (#2509), provisional.
- Decision and rationale: a flush writes out what a stream holds. It has no
  reason to move the position or to change where later writes go
  ([evidence](#evidence)). Rejected alternative: follow the compiler.
- Upstream report: [draft](compiler-bugs/d0045.json) awaiting the human.

## Programs

The reproducer:

```mojo
def main() raises:
    var f = open("a.txt", "rw")
    f.write("abcdef")
    _ = f.seek(1)
    print(end="", file=f, flush=True)
    print(f.read(2))
    _ = f.seek(0)
    f.write("X")
    _ = f.seek(0)
    print(f.read())
```

The compiler's program prints an empty line and `abcdefX`. The fixed one prints
`bc` and `Xbcdef`.

## Evidence

- Without `flush=True` the compiler's program prints `bc` and `Xbcdef`, at
  `-O0` and at `-O3`. The text that `print` writes is in the file in both cases,
  so the flag has nothing left to send.
- The effect depends on how the file was opened, which a flush has no reason
  to ask: a file of mode `"a"` and one open for reading only stay as they are
  (`xr_flush_append_file`, `xr_flush_read_only_position`).
- C's `fcntl(fd, F_GETFL)` shows `O_APPEND` set after the call and not before.

## What does not change

At compile time `print` with `flush=True` stays a `failedEvaluation`
(`xr_comptime_flush`): the ruling is about what the flag does to a file.
