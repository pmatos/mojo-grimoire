# Current decisions: how a run-time failure is read

This page continues [conformance.md](conformance.md#the-suite) with how the
runner separates the reason of a run-time failure from the lines that the
program printed. The compiled program writes both on standard output. The
reason is recorded as the result's `diagnostic`, and is not compared with
the model's.

- **A failed assertion.** The runner takes its diagnostic out of the printed
  lines.
- **`Optional.value()` on an empty value** (#1332). The runner keeps every
  line before the exact final `ABORT:` diagnostic and records the message
  without its location. The absolute path must end in the source filename,
  followed by a positive line and column. A cached build can name an older
  directory. The runner cannot distinguish this diagnostic from an identical
  final line printed by a failing program for a same-named file.
- **A negative integer power** (#1331) **and `Optional.take()` on an empty
  value** (#1332). Their final `ABORT:` line is read the same way, but it
  names the library's source, by a relative path, and not the program's.
- **A `Variant` that holds another type** (#2059). `v[T]` fails as `value()`
  does, with the program's path, and `unwrap`, `replace` and `deinit_with` as
  `take()` does, with the library's.
- **A call of a C function that its library lacks** (#2506). The line names
  the library's source, as that of `take()` does, and ends in
  `symbol not found: NAME`. `NAME` is the text that the program gave, so the
  runner takes any text there, also none.

The human ruled on 2026-12-16 that the line of `value()` is the reason of the
failure, and on 2026-12-22 that the one of `take()` is too (#1332). On
2026-12-30 the human ruled that the runner may read `symbol not found` this
way (#2506).
