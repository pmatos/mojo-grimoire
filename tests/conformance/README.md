# The conformance suite

Mojo programs on which the Lean model is compared with the pinned Mojo
compiler ([docs/decisions/conformance.md](../../docs/decisions/conformance.md#the-suite)).

- `AREA/NAME.mojo` is one program, with a `main`, except the
  `rejected/no_main_*` programs, which show the rejection of a program
  without one. It stays inside the subset
  that the model covers: what the parser reads is listed in
  [semantics-parser.md](../../docs/decisions/semantics-parser.md#the-parser-and-the-driver),
  less the constructs [outside the subset](../../docs/decisions/semantics-parser.md#outside-the-subset),
  which end with exit 3, a result the suite cannot compare.
- `AREA/NAME.json` is its expected result, recorded from the compiler. Do
  not write it by hand.
- [`diagnostics.json`](diagnostics.json) maps the compiler's first error
  to a class of error. See [Diagnostic patterns](diagnostics.md) for
  the matching order and examples grouped by topic.
- `known.json` lists the programs on which the model departs from the
  compiler, each a compiler bug, by an entry of the
  [decision log](../../docs/conformance/decision-log.md).
- `behind.json` lists the programs on which the model is behind since the
  pin moved, each with its issue. Only a move of the pin adds one
  ([moving the pin](../../docs/decisions/conformance-pin.md)).

The programs are written for this project. Never copy a program or an
expected output from the Isabelle formalisation's suite
(ADR-2026-11-15-1908).

## Programs that share their setup

`generated/` holds random programs, kept because they found mistakes that
the other programs missed (#1427). They share two setups, so a file holds
only what differs:

- `error.template` and `run.template` are the setups. The programs `run_*`
  check the order in which getters, setters and destructors run, up to 20
  statements to a program. The programs `error_*` hold one statement each,
  one for each statement shape and class of error, and `error_ok_*` are
  valid.
- `NAME.cases.json` lists programs, one to a line: the name, the
  statements and the compiler's recorded result.

`scripts/conformance_cases.py` assembles the programs when they are run. To
read or run one by itself, print it:

```
scripts/conformance_cases.py tests/conformance/generated/run_1.cases.json run_001
```

To add a program, add a line with its name and statements, such as
`{"name": "run_700", "statements": ["print(x)"]}`, and record the file. A
name is used once in the directory. Start a new file when one would pass
20,000 bytes. `scripts/conformance.py record` and `levels` take a whole cases
file in place of a program. After a change to a template, record again every
file that names it, the sweep's included. After a change to
`error.template`, run `scripts/conformance_statements.py record` too, for
[the random statements](../../docs/decisions/conformance-generated.md#random-statements).
`lean/MojoGrimoireSuite.lean` assembles the same programs for the checks of
every build. Programs cannot import a shared module instead,
because the model reads one file.

In the sweep, a row may hold a whole program of several files in place of
statements, as in [`modules/`](../sweep/modules/README.md):
`{"name": "n", "files": {"main.mojo": "...", "a.mojo": "..."}}`. `entry`
names the file to run when it is not `main.mojo`, and `record` adds `at`,
the file and line of the compiler's first error. A cases file of such
programs has no template. `lean/MojoGrimoireSuite.lean` reads each file as a
program by itself, because the model reads one file.

Those on which the model is wrong are in
[`tests/sweep/generated/`](../sweep/README.md).

## Programs that need an input

A program runs in an empty directory of its own, with no arguments, no
variables in its environment and nothing on standard input. One that needs
more says so in `NAME.input.json` beside it, or in the field `input` of its
row in a cases file. Each field may be left out:

```json
{"stdin": "ab\n", "args": ["7"], "env": {"HOME": "/h"},
 "files": {"in.txt": "1\n2\n", "raw": {"latin1": "a\u00ff"}, "empty/": ""}}
```

`files` holds the files below that directory. A path that ends in `/` is an
empty directory. Bytes that are not UTF-8 are written as `latin1`, one
character for each byte. The compiler's program and the model find the same
input ([`conformance_input.py`](../../scripts/conformance_input.py)).

`record` adds `wrote` to the result when the run changed files: each of them
with what it holds after the run, or null when it is gone. The model must
leave the same. Do not record a program that prints `argv()[0]`, which names
the place where it was built.

## Running it

```sh
scripts/conformance.py check            # the model against the recorded results
scripts/conformance.py record --mojo "$(scripts/install-mojo.sh ../mojo-reference)" [PROGRAM...]
scripts/conformance.py levels --mojo WRAPPER [--jobs N] [PROGRAM...]   # whenever the pin moves
scripts/conformance.py record --mojo WRAPPER --batch [PROGRAM...]      # whenever the pin moves
```

`record` needs the compiler: the pinned nightly wheel, installed outside this
repository by `scripts/install-mojo.sh`. It writes one `NAME.json` per
program, or the results into its cases file, and lists every diagnostic that no pattern of `diagnostics.json`
classifies. A new program is recorded before it is committed, so that `check`
compares it. `record` also builds each program at `-O0`, and refuses to record
one whose result differs there, unless a ruled compiler bug names it, in
`known.json` or in `docs/conformance/compiler-bugs/`; `levels` builds
every program at each optimization level
([conformance.md](../../docs/decisions/conformance.md#optimization-levels)).
