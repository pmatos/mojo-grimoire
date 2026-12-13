# The GM program set

These 40 programs are the fixed examples for the second condition of
[gate GM](https://github.com/pmatos/mojo-grimoire/issues/1329). The pinned
compiler runs 34 and rejects six. The goal is agreement on all 40, including
the class of every rejection.

## Measure agreement

From the repository root, run

```sh
scripts/conformance.py gm
```

This builds the model with `scripts/build-lean.sh`, runs it on the recorded
programs four at a time and prints the score. Use
`scripts/conformance.py gm --no-build` to score an already built model.
A disagreement prints the program and the difference on standard error.
The report exits 0 on full agreement and 1 on a shortfall. An empty set
or a bad argument gives 2. A failed build stops the report with the
build's exit code.

Each adjacent JSON file records the compiler's outcome, printed lines, error
class, diagnostic and exit code. The comparison uses the [suite's
rules](../../docs/decisions/conformance.md#the-suite) for outcome, lines
and class, and also requires the same exit code. This is the build's status
for a rejection and the executable's status otherwise. The diagnostic
explains a rejection, while the class determines agreement. A missing
source file, unreadable or missing result, model error or unclassified
rejection counts against the score. No `known.json` exception applies.
The regular conformance check still runs on `tests/conformance/` alone.

## Programs and dependencies

The last column names the features each program needs. **Core** means
the existing language subset. The numbers refer to the breadth epic's
feature issues. The list traversals use an index, so none requires a
separate list iterator.

| Program | What it exercises | Features |
| --- | --- | --- |
| [adjust_peak](core/adjust_peak.mojo) | Lower the first maximum through a reference to a list element | Core |
| [gcd](core/gcd.mojo) | Reduce a screen ratio by Euclid's algorithm | Core |
| [lease](core/lease.mojo) | Transfer a channel and observe destruction after its last send | Core |
| [odometer](core/odometer.mojo) | Save an explicit copy before mutating a struct | Core |
| [prefix_sums](core/prefix_sums.mojo) | Build a cumulative histogram in place | Core |
| [stack](core/stack.mojo) | Cancel adjacent matching events with short-circuit indexing and pop | Core |
| [early_exit](ranges/early_exit.mojo) | Find an aligned position without materializing a billion entries | Range loops #1029 |
| [scan](ranges/scan.mojo) | Skip bad readings and stop at the sentinel | Range loops #1029 |
| [shifts](ranges/shifts.mojo) | Store ranges, take their lengths, build a list and iterate again | Range loops #1029 and range values #239 |
| [stride](ranges/stride.mojo) | Sample a path in both directions and handle an empty path | Range loops #1029 |
| [triangle](ranges/triangle.mojo) | Nest loops whose inner bound depends on the outer index | Range loops #1029 |
| [archive](strings/archive.mojo) | Classify a file by `startswith` and `endswith` | Strings #238 |
| [command](strings/command.mojo) | Check equality after `lower` and print with `upper` | Strings #238 |
| [frame](strings/frame.mojo) | Frame ASCII, UTF-8 and empty payloads by `byte_length` | Strings #238 |
| [label](strings/label.mojo) | Build labels using `String(Int)`, `+`, `+=` and a transferred result | Strings #238 |
| [budget](numbers/budget.mojo) | Convert an unsigned count to a signed amount beyond 32 bits | Fixed widths #1331 |
| [checksum](numbers/checksum.mojo) | Accumulate packet bytes modulo 256 | Range loops #1029 and fixed widths #1331 |
| [pack_channels](numbers/pack_channels.mojo) | Pack and unpack a 16-bit pixel with masks and shifts | Fixed widths #1331 |
| [temperature](numbers/temperature.mojo) | Convert temperatures and compare against freezing | Floats #1028 |
| [thermostat](numbers/thermostat.mojo) | Correct a sensor reading with a signed byte and widen before scaling | Fixed widths #1331 |
| [ticks](numbers/ticks.mojo) | Measure a clock crossing the unsigned 32-bit boundary | Fixed widths #1331 |
| [weighted_mean](numbers/weighted_mean.mojo) | Average samples with integer weights and a repeating decimal result | Range loops #1029 and floats #1028 |
| [batches](errors/batches.mojo) | Propagate an error through a second raising function | Errors #974 and strings #238 |
| [port](errors/port.mojo) | Print a caught error and handle a valid port | Errors #974 and strings #238 |
| [receipt](errors/receipt.mojo) | Run `finally` on returns from success and recovery | Errors #974 and strings #238 |
| [clock](tuples/clock.mojo) | Return a triple of time units, then index and unpack it | Tuples #1332 |
| [parcel](tuples/parcel.mojo) | Move two parcels into a pair and observe destruction order | Tuples #1332 |
| [threshold](tuples/threshold.mojo) | Return an index and a Boolean flag on each path | Tuples #1332 |
| [discount](optional/discount.mojo) | Apply a discount only when a rate is present | Optional #1332 |
| [permit](optional/permit.mojo) | Transfer a permit into an optional and observe one destruction | Optional #1332 |
| [search](optional/search.mojo) | Distinguish a match at index zero from no match | Optional #1332 |
| [invoice](traits/invoice.mojo) | Call one trait-bound function at two concrete types | Traits and simple generics #1333 |
| [reset](traits/reset.mojo) | Implement a mutating trait method | Traits #1333 |
| [volume](traits/volume.mojo) | Supply a required method that reads fields | Traits #1333 |

### Rejected programs

| Program | Features | Required class |
| --- | --- | --- |
| [absent_index](rejected/absent_index.mojo) | Assign an optional index directly to an integer, #1332 | `typeMismatch` |
| [borrow_peak](rejected/borrow_peak.mojo) | Return a list element with the origin of its list, Core | `escapingReference` |
| [change_counter](rejected/change_counter.mojo) | Pass a loop variable to a mutable parameter, #1029 | `immutablePlace` |
| [narrow_packet](rejected/narrow_packet.mojo) | Narrow a packet size without a conversion, #1331 | `typeMismatch` |
| [typed_port](rejected/typed_port.mojo) | Pass a string where a port number is required, #238 | `typeMismatch` |
| [used_ticket](rejected/used_ticket.mojo) | Read a ticket after redeeming it by transfer, Core | `uninitializedUse` |

## Sources and recording

The programs were written for this project. The scenarios draw on the
Mojo manual's [loop control and temperature conversion][control],
[handling errors][errors] and [implementing a trait][traits], and the
compiler's tests for [steps in both directions][range], [propagation
through a call][propagation] and [return through a cleanup][finally].
Each example uses its own inputs and obtains its result from the pin.

[control]: https://github.com/modular/modular/blob/67106889b245a77b2d68be8c190264002a149ed2/mojo/docs/manual/control-flow.mdx
[errors]: https://github.com/modular/modular/blob/1797a3e6a8ff0194bb56d25d4be6938e11cafcaf/mojo/docs/manual/errors.mdx
[traits]: https://github.com/modular/modular/blob/3e224f31df22ce692c4af621013131fc8ee8bbaf/mojo/docs/manual/traits.mdx
[range]: https://github.com/modular/modular/blob/b4794783dc2b324a550f64f0b5455f417fec81ab/KGEN/test/mojo-integration/for_range.mojo
[propagation]: https://github.com/modular/modular/blob/b4794783dc2b324a550f64f0b5455f417fec81ab/KGEN/test/mojo-integration/error_handling.mojo
[finally]: https://github.com/modular/modular/blob/b4794783dc2b324a550f64f0b5455f417fec81ab/KGEN/test/mojo-integration/try_finally.mojo

When [moving the pin](../../docs/decisions/conformance.md#moving-the-pin),
record the entire set again on the machine with the reference compiler.
From the repository root, use a fresh directory outside the checkout.

```sh
wrapper=$(scripts/install-mojo.sh "$(mktemp -d)")
scripts/conformance.py record --mojo "$wrapper" tests/gm/*/*.mojo
```

The recorder checks the default build against `-O0` before writing each
result. Check its output for any unclassified diagnostic. These records
come from Mojo `1.3.0.dev2026111905 (a549e6a6)`.
