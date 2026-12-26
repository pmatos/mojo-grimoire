import VersoManual
import MojoGrimoire.Parse.BenchmarkSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Measuring how long a function takes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.runSource
*Rule: how often a function is called.* `run(f)` calls `f` in batches and
measures the time of each. The number of calls follows from the settings and
from the times that the clock gives. Let $`W` be `num_warmup_iters`, $`M` be
`max_iters`, $`B` be `max_batch_size`, $`l` be `min_runtime_secs` and $`h` be
`max_runtime_secs`.

First come $`W` calls that do not count. Then an error is raised unless
$`h > l`. If $`B` is not 0, each batch has $`B` calls. Otherwise let $`p` be
the calls of the batch before, the warm-up for the first, and $`d` its time. The
next batch has $`\max(p + 1, \min(10p, \lfloor 1.2lp/d \rfloor))` calls, with 0 for
the quotient where $`d` is 0, and $`10p` in the place of the minimum where
$`l` is 0. While no call has counted, it has at most
$`M`.

The run ends before a batch once the time that counts is at least $`l`, if the
batch would bring the calls above $`M` or if that time is at least $`h`. An
error of `f` ends the run at once.
:::

:::readable MojoGrimoire.Parse.reportSource
*Rule: the report of a run.* A report counts the last tenth of the batches,
rounded up, or all of them if $`B` is not 0. `iters()` is the sum of their
calls, `duration()` the sum of their times, `mean()` the quotient of the two,
and `min()` and `max()` are the least and the greatest mean of a batch. A time
is in seconds, or in the unit given: `Unit.ns`, `Unit.us`, `Unit.ms` or
`Unit.s`. Any other text means seconds. `print()` and `as_string()` have a
fixed layout.
:::

:::readable MojoGrimoire.Parse.benchPartsSource
*Definition: the settings of a `Bench`.* A `BenchConfig` has the settings of
`run`, with 10 calls of warm-up, at most 1000 calls, no least time and one
second at most, and it says how the table looks. A `BenchId` is a name and
perhaps a second part. A `Bencher` tells a function how many calls to make,
`num_iters`, and holds the time that they took, `elapsed`. `iter(g)` makes the
calls and sets the time, for a `g` that may raise and for one that may not, `iter_custom(g)` takes the time that `g` gives, and
`iter_preproc(x, g, p)` calls `p` before each call, outside the time.
:::

:::readable MojoGrimoire.Parse.benchSource MojoGrimoire.Parse.measureSource
*Rule: a table of measurements.* `bench_function(f, id)` prints `Running` and
the name, and calls `f` with a `Bencher` once for each batch of the rule above,
as often as `num_repetitions` says. With `show_progress` off it prints one dot.
With `fixed_iterations=n` there is one batch of `n` calls and no warm-up. A
function that takes no `Bencher` is measured in the same way, but without regard
to `fixed_iterations`. In
`Mode.test`, `f` gets one call to make and nothing is kept or printed.
`bench_with_input` passes a value on to `f`.

`dump_report()` prints a row for each measurement: its name, the mean in
milliseconds, the calls that count, and a column for each `ThroughputMeasure`,
with `N/A` where a row has none.
:::

:::readable MojoGrimoire.Parse.benchmarkSources
*Definition: which texts a program gets.* A program that imports one of these
names has all the texts that the name needs. The names that it does not import
stay free for its own declarations.
:::

```pins
MojoGrimoire.Parse.measureSource 14981466844886014102

MojoGrimoire.Parse.runSource 5329095639412201717

MojoGrimoire.Parse.reportSource 3547282477690898717

MojoGrimoire.Parse.benchPartsSource 15437958803511955379

MojoGrimoire.Parse.benchSource 17074848408403783795

MojoGrimoire.Parse.benchmarkSources 16356810138638845886
```
