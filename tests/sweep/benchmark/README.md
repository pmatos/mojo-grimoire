# Feature: measuring with std.benchmark

A feature of the rule loop (#2055)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): `run`,
which calls a function many times and reports how long it took, and `Bench`,
which prints a table of such reports. `Bench` is in 36 files of 6 public
repositories and `run` in 26 files of 15. `keep` and `black_box` are in
[hold-back](../hold-back/README.md). The names are in `std.benchmark`
(`b_batch`), and in `std.benchmark.benchmark` or `std.benchmark.bencher`
(`b_module`, `r_report`). One that a program does not import is free for a
declaration of its own (`r_ownnames`).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The first hypothesis was that nobody can say how
often the function is called, since that depends on the clock. That is wrong:
**the number of calls is a formula of the settings and of the measured
times**. `Bencher.iter_custom` lets a program state the times itself, which
showed the formula. It gave the calls of each of 230 further random settings.

1. **Settings.** `W` warm-up calls, at most `M` calls, batches of `B` calls
   (0: no fixed size), at least `lo` and at most `hi` seconds. For `run(f,
   num_warmup_iters, max_iters, min_runtime_secs, max_runtime_secs,
   max_batch_size)` they are by default 1, 1,000,000,000, 0, 0.1 and 60
   (in the order `W`, `M`, `B`, `lo`, `hi`), for `BenchConfig` 10, 1000, 0, 0
   and 1 (`b_config`, `f_order`).
2. **Warm-up.** First come `W` calls, which are not counted, unless `W` is 0.
   Then, if `hi` is not greater than `lo`, an error is raised: "max_runtime_secs
   should be strictly greater than min_runtime_secs" (`f_times`).
3. **Batches.** The calls come in batches. The next one has `n` calls:
   - if `B` is not 0, `n` = `B`;
   - otherwise let `p` be the calls of the batch before, the warm-up for the
     first one, and `d` its time. The guess is 1.2·`lo`·`p`/`d`, rounded
     down, but at most 10`p` (just 10`p` if `lo` is 0, and 0 if `d` is 0 and
     `lo` is not), and then at least `p` + 1. While no call has been counted,
     `n` is also at most `M`.
4. **The end.** Before each batch: once the time counted is at least `lo`,
   the run stops if `n` more calls would make more than `M`, or if the time is
   at least `hi` (`b_batches`, `b_batches_edge`, `b_batches_random`, `f_many`).
   So with `lo` = 0 and a quick function the calls are certain: after a
   warm-up of 1, the batches have 10, 100, 1000, … calls.
   With `lo` above 0 the run goes past `M` until the time is over.
5. **The report** counts only the last tenth of the batches, rounded up, or
   all of them if `B` is not 0. `iters()` is the sum of their calls,
   `duration()` the sum of their times, `mean()` the quotient, `min()` and
   `max()` the least and greatest mean of a batch (`r_report`, `r_sig`). An
   empty report has the mean `nan` (`r_empty`). A time is in seconds unless
   the call names a unit, `Unit.ns`, `"us"` or `"ms"`; an unknown unit is
   seconds (`r_unit_bad`). `print` and `as_string` give a fixed layout
   (`r_print`). A report is not `Writable` (`r_write`).
6. **`Bench`.** `bench_function(f, BenchId(name))` prints `Running name`, once
   for each of `num_repetitions`, and measures `f`. With `show_progress` off it
   prints one dot instead, with no new line (`b_quiet`). A second part of the
   `BenchId` is added as `/input_id:part` (`b_input`, `b_iter`). If `f` takes a
   `Bencher`, it is called once for each batch, with the calls to make in
   `num_iters`; `iter(g)` makes them and sets `elapsed` (`b_iter`,
   `b_bencher`). `iter_preproc` calls a second function before each call,
   outside the time (`b_preproc`). `bench_with_input` passes a value on
   (`b_with`). With `fixed_iterations=n` there is one batch of `n` and no
   warm-up (`b_fixed`, `b_reps2`), but a function that takes no `Bencher` is
   measured as if `fixed_iterations` were not given (`b_plain_fixed`,
   `b_forms`). `b.iter(g)` can raise only when `g` can (`b_calm`,
   `b_calm_raise`, `bl_iter_raises`, `bl_iter_error`). With `Mode.test`, `f` is called for one call
   and nothing is kept or printed (`b_mode`).
   The function is read, not copied: what it captured dies after its last use
   (`b_order`), also when it owns that (`bl_owned`).
7. **The table.** `dump_report()` prints a row for each measurement: its name,
   the mean in milliseconds, the calls, and a column for each
   `ThroughputMeasure`, in 10⁹ units a second, `N/A` where a row has none
   (`b_table`, `b_metric`, `b_metric_name`). `format` chooses the layout, and
   `verbose_timing` adds columns (`b_quiet`). With no row there are
   no such columns, and the format `table` prints `No benchmarks recorded...`
   right after the unfinished header (`b_empty`, `b_empty_formats`).
   `print(m)` prints the same.
8. **Errors.** An error of `f` leaves `run` and `bench_function` at once
   (`f_raise`, `f_raise2`, `b_raise`), and both raise (`f_noraise`, `r_const`).
   The result of `run` may be left unread (`f_drop`). The function
   takes no arguments and gives no result (`f_args`, `f_result`, `b_args`), and
   is an argument, not a parameter in brackets (`f_brackets`). A name must be a
   `BenchId` (`b_idless`). A program may declare a struct with the name of a parameter of the library, `T` (`nm_*`).

## In the model

`run`, `Bench` and their types are texts in the language itself
(`Parse/BenchmarkSource`), as
[semantics-testing.md](../../../docs/decisions/semantics-testing.md) says. A
call takes a tenth of a millisecond there. The model agrees with every probe
of this folder. `Bencher.iter` is declared twice, since `b.iter(g)` cannot
raise where `g` cannot (`b_calm`)
([variadic-overloads](../variadic-overloads/README.md)).
