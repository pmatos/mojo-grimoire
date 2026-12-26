import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Core.Library

/-!
The text of `run` and `Bench` of `std.benchmark` (#2055) in the language
itself, for a program that imports a name of them
(`MojoGrimoire.Parse.withBuildSources`). The rule is in
`tests/sweep/benchmark/README.md`: how often a function is called is a formula
of the settings and of the times that the clock gives.

How long a call takes is not a matter of the language. Here each takes a
tenth of a millisecond, for which the text sleeps, so that a run with a least
time ends.

Every name that a program can import ends in `_` here. It loses the `_` in a
program that imports it, so that a program may use the others for its own
(`benchmarkSources`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The units of time, a batch of calls with the time they took in
nanoseconds, and the report on some batches, which counts the significant
ones. -/
def reportSource : String := r#"
struct Unit_:
    comptime ns = "ns"
    comptime us = "us"
    comptime ms = "ms"
    comptime s = "s"

def _divisor(unit: String) -> Int:
    if unit == "ns":
        return 1
    if unit == "us":
        return 1000
    if unit == "ms":
        return 1000000
    return 1000000000

@fieldwise_init
struct Batch_(Copyable, Movable):
    var duration: Int
    var iterations: Int
    var _is_significant: Bool

    def mean(self, unit: String = "s") -> Float64:
        return Float64(self.duration) / Float64(self.iterations) / Float64(_divisor(unit))

struct Report_(Copyable, Movable):
    var warmup_duration: Int
    var runs: List[Batch_]

    def __init__(out self):
        self.warmup_duration = 0
        self.runs = []

    def __init__(out self, warmup_duration: Int, var runs: List[Batch_]):
        self.warmup_duration = warmup_duration
        self.runs = runs^

    def iters(self) -> Int:
        var n = 0
        for b in self.runs:
            if b._is_significant:
                n += b.iterations
        return n

    def duration(self, unit: String = "s") -> Float64:
        var n = 0
        for b in self.runs:
            if b._is_significant:
                n += b.duration
        return Float64(n) / Float64(_divisor(unit))

    def mean(self, unit: String = "s") -> Float64:
        return self.duration(unit) / Float64(self.iters())

    def min(self, unit: String = "s") -> Float64:
        if len(self.runs) == 0:
            return 0
        var m = 1.7976931348623157e308
        for b in self.runs:
            if b._is_significant and b.mean(unit) < m:
                m = b.mean(unit)
        return m

    def max(self, unit: String = "s") -> Float64:
        if len(self.runs) == 0:
            return 0
        var m = -1.7976931348623157e308
        for b in self.runs:
            if b._is_significant and b.mean(unit) > m:
                m = b.mean(unit)
        return m

    def as_string(self, unit: String = "s") -> String:
        var line = "-" * 80
        var r = line + "\nBenchmark Report (" + unit + ")\n" + line + "\n"
        r += "Mean: " + String(self.mean(unit)) + "\n"
        r += "Total: " + String(self.duration(unit)) + "\n"
        r += "Iters: " + String(self.iters()) + "\n"
        r += "Warmup Total: " + String(Float64(self.warmup_duration) / Float64(_divisor(unit))) + "\n"
        r += "Fastest Mean: " + String(self.min(unit)) + "\n"
        r += "Slowest Mean: " + String(self.max(unit)) + "\n"
        return r

    def print(self, unit: String = "s"):
        print(self.as_string(unit))

    def print_full(self, unit: String = "s"):
        self.print(unit)
        for i in range(len(self.runs)):
            print("Batch:", i + 1)
            print("Iterations:", self.runs[i].iterations)
            print("Mean:", self.runs[i].mean(unit))
            print("Duration:", Float64(self.runs[i].duration) / Float64(_divisor(unit)))
            print()
"#

/-- `run`. `_next` gives the calls of the next batch from those of the one
before and the time they took, `_over` whether the run ends before it, and
`_mark` finds the batches that a report counts. -/
def runSource : String := r#"
@fieldwise_init
struct _Limits(Copyable, Movable):
    var warmup: Int
    var iters: Int
    var least: Int
    var most: Int
    var batch: Int

def _next(l: _Limits, runs: List[Batch_], before: Int, spent: Int, counted: Int) -> Int:
    if l.batch != 0:
        return l.batch
    var guess = 10 * before
    if l.least > 0:
        var n = Int(1.2 * Float64(l.least) * Float64(before) / Float64(spent)) if spent != 0 else 0
        guess = min(n, guess)
    guess = max(guess, before + 1)
    return min(guess, l.iters) if counted == 0 else guess

def _mark(l: _Limits, mut runs: List[Batch_]):
    var last = len(runs)
    var first = 0 if l.batch != 0 else last - (last + 9) // 10
    for i in range(last):
        runs[i]._is_significant = i >= first

def _check(l: _Limits) raises:
    if l.most <= l.least:
        raise Error("max_runtime_secs should be strictly greater than min_runtime_secs")

def _over(l: _Limits, counted: Int, spent: Int, n: Int) -> Bool:
    return spent >= l.least and (counted + n > l.iters or spent >= l.most)

def run_[
    T: def() raises -> None
](
    f: T,
    num_warmup_iters: Int = 1,
    max_iters: Int = 1000000000,
    min_runtime_secs: Float64 = 0.1,
    max_runtime_secs: Float64 = 60,
    max_batch_size: Int = 0,
) raises -> Report_:
    var l = _Limits(
        num_warmup_iters, max_iters, Int(min_runtime_secs * 1e9), Int(max_runtime_secs * 1e9), max_batch_size
    )
    var spent = 0
    if l.warmup != 0:
        var start = perf_counter_ns()
        for _ in range(l.warmup):
            f()
        sleep(0.0001 * Float64(l.warmup))
        spent = Int(perf_counter_ns() - start)
    _check(l)
    var r = Report_()
    r.warmup_duration = spent
    var before = l.warmup
    var counted = 0
    var total = 0
    while True:
        var n = _next(l, r.runs, before, spent, counted)
        if _over(l, counted, total, n):
            break
        var start = perf_counter_ns()
        for _ in range(n):
            f()
        sleep(0.0001 * Float64(n))
        spent = Int(perf_counter_ns() - start)
        r.runs.append(Batch_(spent, n, False))
        before = n
        counted += n
        total += spent
    _mark(l, r.runs)
    return r^
"#

/-- The types that a `Bench` uses. A `Bencher` holds how many calls to make
and how long they took. -/
def benchPartsSource : String := r#"
@fieldwise_init
struct Format_(ImplicitlyCopyable, Movable, Equatable, Writable):
    var value: String
    comptime csv = Self("csv")
    comptime tabular = Self("tabular")
    comptime table = Self("table")

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.value)

@fieldwise_init
struct Mode_(ImplicitlyCopyable, Movable, Equatable):
    var value: Int
    comptime benchmark = Self(0)
    comptime test = Self(1)

@fieldwise_init
struct BenchMetric_(ImplicitlyCopyable, Movable):
    var code: Int
    var name: String
    var unit: String
    comptime elements = Self(0, "throughput", "GElems/s")
    comptime bytes = Self(1, "DataMovement", "GB/s")
    comptime flops = Self(2, "Arithmetic", "GFLOPS/s")

@fieldwise_init
struct ThroughputMeasure_(Copyable, Movable):
    var metric: BenchMetric_
    var value: Int

    def compute(self, elapsed_sec: Float64) -> Float64:
        return Float64(self.value) * 1e-9 / elapsed_sec

struct BenchId_(Copyable, Movable):
    var func_name: String
    var input_id: Optional[String]

    def __init__(out self, func_name: String, input_id: String):
        self.func_name = func_name
        self.input_id = input_id

    def __init__(out self, func_name: String):
        self.func_name = func_name
        self.input_id = None

struct BenchConfig_(Copyable, Movable):
    var min_runtime_secs: Float64
    var max_runtime_secs: Float64
    var num_warmup_iters: Int
    var max_batch_size: Int
    var max_iters: Int
    var num_repetitions: Int
    var flush_denormals: Bool
    var show_progress: Bool
    var format: Format_
    var out_file_format: Format_
    var verbose_timing: Bool
    var verbose_metric_names: Bool

    def __init__(
        out self,
        *,
        min_runtime_secs: Float64 = 0,
        max_runtime_secs: Float64 = 1,
        num_warmup_iters: Int = 10,
        max_batch_size: Int = 0,
        max_iters: Int = 1000,
        num_repetitions: Int = 1,
        flush_denormals: Bool = True,
    ):
        self.min_runtime_secs = min_runtime_secs
        self.max_runtime_secs = max_runtime_secs
        self.num_warmup_iters = num_warmup_iters
        self.max_batch_size = max_batch_size
        self.max_iters = max_iters
        self.num_repetitions = num_repetitions
        self.flush_denormals = flush_denormals
        self.show_progress = True
        self.format = Format_.table
        self.out_file_format = Format_.csv
        self.verbose_timing = False
        self.verbose_metric_names = True

@fieldwise_init
struct BenchmarkInfo_(Copyable, Movable):
    var name: String
    var result: Report_
    var measures: List[ThroughputMeasure_]

struct Bencher_:
    var num_iters: Int
    var elapsed: Int

    def __init__(out self, num_iters: Int):
        self.num_iters = num_iters
        self.elapsed = 0

    def iter[E: AnyType, //, F: def() raises E -> None](mut self, f: F) raises E:
        var start = perf_counter_ns()
        for _ in range(self.num_iters):
            f()
        sleep(0.0001 * Float64(self.num_iters))
        self.elapsed = Int(perf_counter_ns() - start)

    def iter[F: def() -> None](mut self, f: F):
        var start = perf_counter_ns()
        for _ in range(self.num_iters):
            f()
        sleep(0.0001 * Float64(self.num_iters))
        self.elapsed = Int(perf_counter_ns() - start)

    def iter_custom[F: def(Int) -> Int](mut self, func: F):
        self.elapsed = func(self.num_iters)

    def iter_preproc[
        T: AnyType, //, I: def(mut T) -> None, P: def(mut T) -> None
    ](mut self, mut state: T, iter_fn: I, preproc_fn: P):
        for _ in range(self.num_iters):
            preproc_fn(state)
            var start = perf_counter_ns()
            iter_fn(state)
            sleep(0.0001)
            self.elapsed += Int(perf_counter_ns() - start)
"#

/-- The method `bench_function` of `Bench` for a function of the type `bound`, whose calls
of one batch `call` makes with the `Bencher` `b`, and the method `measure` that measures
it. `fixed` gives the number of iterations that a call may fix, or `None` where the
library passes over it. -/
def measureSource (measure bound call fixed : String) : String := r#"
    def bench_function[
        F: "# ++ bound ++ r#"
    ](
        mut self,
        func: F,
        bench_id: BenchId_,
        measures: List[ThroughputMeasure_] = [],
        fixed_iterations: Optional[Int] = None,
    ) raises:
        if self.mode == Mode_.test:
            var b = Bencher_(1)
            "# ++ call ++ r#"
            return
        for _ in range(self.config.num_repetitions):
            self."# ++ measure ++ r#"(func, bench_id, measures, "# ++ fixed ++ r#")

    def "# ++ measure ++ r#"[
        F: "# ++ bound ++ r#"
    ](
        mut self,
        func: F,
        bench_id: BenchId_,
        measures: List[ThroughputMeasure_],
        fixed_iterations: Optional[Int],
    ) raises:
        var name = bench_id.func_name
        if bench_id.input_id:
            name += "/input_id:" + bench_id.input_id.value()
        if self.config.show_progress:
            print("Running", name)
        else:
            print(".", end="")
        var l = _Limits(
            self.config.num_warmup_iters,
            self.config.max_iters,
            Int(self.config.min_runtime_secs * 1e9),
            Int(self.config.max_runtime_secs * 1e9),
            self.config.max_batch_size,
        )
        var r = Report_()
        if fixed_iterations:
            var b = Bencher_(fixed_iterations.value())
            "# ++ call ++ r#"
            r.runs.append(Batch_(b.elapsed, b.num_iters, True))
        else:
            var spent = 0
            if l.warmup != 0:
                var b = Bencher_(l.warmup)
                "# ++ call ++ r#"
                spent = b.elapsed
            _check(l)
            r.warmup_duration = spent
            var before = l.warmup
            var counted = 0
            var total = 0
            while True:
                var n = _next(l, r.runs, before, spent, counted)
                if _over(l, counted, total, n):
                    break
                var b = Bencher_(n)
                "# ++ call ++ r#"
                spent = b.elapsed
                r.runs.append(Batch_(spent, n, False))
                before = n
                counted += n
                total += spent
            _mark(l, r.runs)
        self.info_vec.append(BenchmarkInfo_(name, r^, measures.copy()))
"#

/-- `Bench`: `bench_function` measures a function as `run` does, and
`dump_report` prints a table of the measurements. -/
def benchSource : String := r#"
def _has(xs: List[Int], x: Int) -> Bool:
    for y in xs:
        if y == x:
            return True
    return False

def _padded(s: String, n: Int) -> String:
    return s + " " * (n - s.byte_length())

struct Bench_(Writable):
    var config: BenchConfig_
    var mode: Mode_
    var info_vec: List[BenchmarkInfo_]

    def __init__(out self, config: Optional[BenchConfig_] = None, mode: Mode_ = Mode_.benchmark):
        self.config = config.value().copy() if config else BenchConfig_()
        self.mode = mode
        self.info_vec = []

"# ++ measureSource "_measure_plain" "def() raises -> None" "b.iter(func)" "None" ++
  measureSource "_measure" "def(mut Bencher_) raises -> None" "func(b)" "fixed_iterations" ++ r#"    def bench_with_input[
        T: AnyType, F: def(mut Bencher_, T) raises -> None
    ](
        mut self, func: F, bench_id: BenchId_, input: T, measures: List[ThroughputMeasure_] = []
    ) raises:
        def one(mut b: Bencher_) raises {imm func, imm input}:
            func(b, input)

        self.bench_function(one, bench_id, measures)

    def _cells(self) -> List[List[String]]:
        var rows: List[List[String]] = []
        var head: List[String] = ["name", "met (ms)", "iters"]
        var codes: List[Int] = []
        for info in self.info_vec:
            for m in info.measures:
                if not _has(codes, m.metric.code):
                    codes.append(m.metric.code)
                    head.append(m.metric.name + " (" + m.metric.unit + ")")
        if self.config.verbose_timing and len(self.info_vec) != 0:
            head.extend(["min (ms)", "mean (ms)", "max (ms)", "duration (ms)"])
        rows.append(head^)
        for info in self.info_vec:
            var name = info.name
            if self.config.format == Format_.csv:
                name = '"' + name + '"'
            var row: List[String] = [name, String(info.result.mean("ms")), String(info.result.iters())]
            for c in codes:
                var cell: String = "N/A"
                for m in info.measures:
                    if m.metric.code == c:
                        cell = String(m.compute(info.result.mean("s")))
                row.append(cell)
            if self.config.verbose_timing:
                row.append(String(info.result.min("ms")))
                row.append(String(info.result.mean("ms")))
                row.append(String(info.result.max("ms")))
                row.append(String(info.result.duration("ms")))
            rows.append(row^)
        return rows^

    def _text(self) -> String:
        var csv = self.config.format == Format_.csv
        var table = self.config.format == Format_.table
        var sep: String = " | " if table else ("," if csv else ", ")
        var start: String = "| " if table else ""
        var stop: String = " |" if table else ""
        var rows = self._cells()
        if len(self.info_vec) == 0:
            return start + sep.join(rows[0]) + ("No benchmarks recorded..." if table else "") + "\n"
        var widths: List[Int] = []
        for k in range(len(rows[0])):
            var w = 0
            for row in rows:
                w = max(w, row[k].byte_length())
            widths.append(0 if csv else w)
        var r = String()
        for i in range(len(rows)):
            var cells: List[String] = []
            for k in range(len(widths)):
                cells.append(rows[i][k] if csv else _padded(rows[i][k], widths[k]))
            r += start + sep.join(cells) + stop + "\n"
            if i == 0 and table:
                var dashes: List[String] = []
                for w in widths:
                    dashes.append("-" * w)
                r += start + sep.join(dashes) + stop + "\n"
        return r

    def dump_report(mut self) raises:
        print(self._text())

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self._text())
"#

/-- The texts for a program that imports the names `imported`: those of `Bench`
only where one of its names is among them. -/
def benchmarkSources (imported : List Name) : List String :=
  let asked := imported.filter benchmarkNames.contains
  let measured := asked.filter (measuringNames.contains ·)
  if asked.isEmpty then [] else
  let texts := [reportSource, runSource] ++
    if measured.length == asked.length then [] else [benchPartsSource, benchSource]
  texts.map fun text => asked.foldl (fun t x => t.replace (x ++ "_") x) text

end MojoGrimoire.Parse
