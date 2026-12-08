# Decision log

Mojo has no written specification. The open-source Mojo compiler at the pinned
version is the reference, and the Lean model follows it (ADR-2026-11-15-1907).
This log records where the model departs from the compiler, and why.

A disagreement in which the model is wrong is a model bug. It is fixed, not
logged: the PR that fixes it says what changed, and the suite program that
found it keeps it fixed. The human ruled this on 2026-11-16.

Every departure is a **compiler bug**: the compiler is wrong, and the model
does exactly what the fixed compiler would do. Its entry says what that
behaviour is, gives the evidence for it, and links an upstream report when
there is one. There is no other kind of departure; the only other entries
record the moves of the Mojo pin. The human ruled out spec decisions on
2026-11-19 (ADR-2026-11-15-1907). A ruling is provisional until the human has
discussed it with Modular.

Every compiler bug that the human rules on is also listed in
[compiler-bugs.json](compiler-bugs.json), whose entry, one file per
D-id in [compiler-bugs/](compiler-bugs/), holds a minimal reproducer and
the state of its upstream report, so that it can be confirmed later on a
newer compiler. Upstream reports are filed only with the human's approval.

Each entry below keeps a summary, with the heading `### D-NNNN: <title>`
that `scripts/conformance.py` looks for when `known.json` cites the entry.
An entry whose detail would push this file past the file-size budget
(ADR-2026-11-15-1901) keeps it on a page of its own,
`decision-log-dNNNN.md`, which the summary links.

## Pinned reference

| Component | Version | Commit | Where it is pinned |
| --------- | ------- | ------ | ------------------ |
| Lean      | 4.36.0  | n/a    | `lean/lean-toolchain` |
| Mojo      | nightly 1.3.0.dev2026111905, which reports `Mojo 1.3.0.dev2026111905 (a549e6a6)` | none public; source read at `10c54f6f5bf5725e3da0d189a67735594696a262` of `modular/modular` | the version in `MojoGrimoire.referenceMojo`; the wheels and their sha256 in `scripts/install-mojo.sh` |

Each move of the Mojo pin gets an entry below.

## Entry template

Each entry follows [the template](decision-log-template.md).

## Entries

### D-0001: pin Mojo 1.2.0 as the reference

- Date: 2026-11-15
- Mojo release and commit: 1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868)
- Program: n/a
- Compiler: n/a
- Model: n/a
- Classification: n/a, a pin is not a disagreement
- Decision and rationale: the reference is the commit of the tag
  `mojo/v1.2.0`, the newest tag of the 1.2 release line on 2026-11-15.
  `scripts/build-mojo.sh`, removed by D-0007, built the compiler from a
  checkout at that commit and refused any other. The Phase 0 baseline at this pin is
  [phase0-baseline.md](phase0-baseline.md).

### D-0002: a store into a list element after a call that grows the list

- Date: 2026-11-16
- Mojo release and commit: 1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868);
  reproduces unchanged on the pinned nightly 1.3.0.dev2026111905 (D-0007)
- Program: `tests/conformance/lists/store_after_grow.mojo`
- Compiler: `xs[0] = bump(xs)`, where `bump` appends to `xs`, locates the
  element before the call and stores into a stale buffer, printing `1 3`
  ([detail](decision-log-d0002.md#compiler)).
- Model: evaluates the index and checks it against the list before the
  call, as the compiler does, then locates the element again once the
  value is evaluated, so it prints `5 3`; the shrinking and `ref` forms
  are on [the detail page](decision-log-d0002.md#model).
- Classification: compiler bug, ruled by the human on 2026-11-16 (#57).
- Decision and rationale: the model keeps its behaviour, since the
  compiler's store writes to memory the list no longer owns
  ([detail](decision-log-d0002.md#decision-and-rationale)).
- Upstream report: not filed; [the draft](compiler-bugs/d0002.json)
  awaits the human.

### D-0003: a variable that ends partly built is rejected (R, provisional)

- Date: 2026-11-18, revised 2026-11-19
- Mojo release and commit: 1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868);
  reproduces unchanged on the pinned nightly 1.3.0.dev2026111905 (D-0007)
- Programs: thirteen in `tests/conformance/structs/`, from
  `field_by_field_unset_destroyed.mojo` on, and
  `rejected/field_by_field_move_all_one_path.mojo`, all listed on
  [the detail page](decision-log-d0003.md#programs).
- Compiler: a struct variable whose fields are assigned one by one is
  destroyed whole even when some were never assigned, running their
  destructors on whatever memory they hold; it rejects the same shapes
  when a field was moved out instead
  ([detail](decision-log-d0003.md#compiler)).
- Model: rejects as `partiallyDestroyed` a variable, or a part assigned
  whole, that may end with a field never assigned or moved out while it
  may hold another, on some path
  ([detail](decision-log-d0003.md#model)).
- Classification: compiler bug, ruled by the human on 2026-11-17 (#51);
  its fixed behaviour, R, ruled on 2026-11-19 (#51), is **provisional**
  until the human has discussed it with Modular.
- Decision and rationale: the fixed compiler applies its rule for a field
  moved out to a field never assigned, at a join of paths too. R replaces
  the 2026-11-17 behaviour, which matched neither the compiler nor R
  ([evidence](decision-log-d0003.md#evidence-for-r)).
- Upstream report: not filed; [the draft](compiler-bugs/d0003.json)
  awaits the human.

### D-0004: `@fieldwise_init` inside a cycle of structs through a list

- Date: 2026-11-18, reduced 2026-11-19 at the move to the nightly (D-0007)
- Mojo release and commit: 1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868);
  nightly 1.3.0.dev2026111905 since D-0007
- Program: `tests/conformance/structs/cycle_fieldwise_init_holder_first.mojo`
- Compiler: rejects a cycle of structs through a list when `@fieldwise_init`
  is on the struct that holds the other by value and that struct is
  declared first, with "non-'Deinitable' type"; the hand-written
  initializer compiles ([detail](decision-log-d0004.md#compiler)).
- Model: accepts it, as it accepts the hand-written form, and prints `1`.
- Classification: compiler bug, ruled by the human on 2026-11-18 (#47).
- Decision and rationale: the decorator is documented to produce the
  hand-written initializer; the error is probably D-0006's
  ([detail](decision-log-d0004.md#decision-and-rationale); what the
  nightly fixed is [there too](decision-log-d0004.md#fixed-by-the-nightly)).
- Upstream report: not filed; [the draft](compiler-bugs/d0004.json)
  awaits the human.

### D-0005: a list literal of any length but 1 that initializes an `Int`

- Date: 2026-11-19; resolved the same day at the move to the nightly (D-0007)
- Mojo release and commit: 1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868)
- Programs, in `tests/conformance/basics/`: `int_literal_length_two`,
  `int_literal_length_three` and `int_literal_length_evaluated`.
- Compiler: 1.2.0 accepted a list literal of any length where an `Int` is
  expected, kept its first element, and crashed on an empty one
  ([detail](decision-log-d0005.md#compiler)).
- Model: rejects a literal of `Int`s of every length but 1 as
  `noMatchingInit` (#154).
- Classification: compiler bug, ruled by the human on 2026-11-19 (#122),
  provisional.
- Decision and rationale: the model rejects these literals, as the stdlib
  documents. The nightly rejects them too, so the three programs agree and
  `known.json` no longer lists them ([detail](decision-log-d0005.md#resolved-at-the-nightly)).
- Upstream report: none needed, since the nightly fixes it.

### D-0006: a struct cycle through a list, rejected as non-'Deinitable'

- Date: 2026-11-19
- Mojo release and commit: 1.2.0 (527d069ee11a41ac5320af1f9402db0a66b2b868);
  reproduces unchanged on the pinned nightly 1.3.0.dev2026111905 (D-0007)
- Programs: nine under `tests/conformance/rejected/`, listed on
  [the detail page](decision-log-d0006.md#programs).
- Compiler: rejects a struct on a cycle of fields whose edges are lists
  and arrays only, such as `struct Node: var children: List[Node]`, with
  "has non-'Deinitable' type", and accepts some of these cycles when
  structs on it have a `__deinit__` ([detail](decision-log-d0006.md#compiler)).
- Model: accepts every struct cycle with a list edge, and rejects every
  cycle with no list edge (`recursiveStruct`).
- Classification: compiler bug, ruled by the human on 2026-11-19 (#136),
  provisional.
- Decision and rationale: the fixed compiler accepts every struct cycle
  with at least one list edge, since a list field has a fixed size
  ([detail](decision-log-d0006.md#decision-and-rationale)).
- Upstream report: modular/modular#7398 and modular/modular#7290, filed by
  others; no new report is needed.

### D-0007: pin the nightly 1.3.0.dev2026111905 as the reference

- Date: 2026-11-19
- Mojo release and commit: 1.3.0.dev2026111905, which reports
  `Mojo 1.3.0.dev2026111905 (a549e6a6)`; its own commit is not public, and
  its source is read at `10c54f6f5bf5725e3da0d189a67735594696a262` of
  `modular/modular`, "[Release] Pin lockfiles to Mojo 1.3.0.dev2026111905"
- Program: n/a
- Compiler: n/a
- Model: n/a
- Classification: n/a, a pin is not a disagreement
- Decision and rationale: the human ruled on 2026-11-19 that the reference
  is the latest nightly, pinned as the wheel `mojo==1.3.0.dev2026111905`
  from Modular's nightly index and checked by sha256 (#160). Every suite
  program was recorded again from it; what changed, and how the wheels
  are checked, is on [the detail page](decision-log-d0007.md).

### D-0008: a range whose start and end lie 2^63 apart aborts (provisional)

- Date: 2026-11-19
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007); 1.2.0
  (527d069ee11a41ac5320af1f9402db0a66b2b868) aborts the same way
- Programs: none in the suite; `#guard` tests in
  `lean/MojoGrimoireTest/Parse/ListRange.lean` pin the cases
  ([why](decision-log-d0008.md#programs)).
- Compiler: `List[Int](range(start, end, step))` aborts at run time when
  the range is not empty and `start - end` is ±2^63, such as
  `range(-1, Int.MAX, Int.MAX)` ([detail](decision-log-d0008.md#compiler)).
- Model: builds the plain list, `[-1, 9223372036854775806]` for
  `range(-1, Int.MAX, Int.MAX)`.
- Classification: compiler bug, ruled by the human on 2026-11-19 (#121),
  provisional.
- Decision and rationale: the fixed compiler builds the range's elements,
  none of which overflows; only the reserved size does
  ([detail](decision-log-d0008.md#decision-and-rationale)).
- Upstream report: not filed; [the draft](compiler-bugs/d0008.json)
  awaits the human.

### D-0009: an index of an `Int` other than 0 is ignored (provisional)

- Date: 2026-11-21
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: five in `tests/conformance/basics/`, `int_index_*`, listed on
  [the detail page](decision-log-d0009.md#programs).
- Compiler: `Int` is `SIMD[DType.int, 1]`, whose `__getitem__` and
  `__setitem__` check no index. `k[1]`, `k[-1]` and `k[three()]` read `k`,
  and `k[1] = 5` stores into it, with no error, also with `-O0` and
  `-D ASSERT=all` ([detail](decision-log-d0009.md#compiler)).
- Model: index 0 reads and writes the `Int`; any other index is checked
  as an array's of length 1: `constantIndexOutOfBounds` or `negativeIndex`
  for a constant one, `indexOutOfBounds` at run time for a computed one.
  The same checks apply to `k[i]` passed `mut` or `ref`, which the model
  passes as a temporary, written back for `mut` and held immutably for
  `ref`, as the compiler does
  (#222, [D-0009 in detail](decision-log-d0009.md#model)).
- Classification: compiler bug, ruled by the human on 2026-11-20 (#127),
  option A. The ruling is provisional, until the human has discussed it
  with Modular.
- Decision and rationale: the fixed compiler applies its own rule for
  arrays on the pin, by analogy, since neither the docs nor the compiler
  state one for `Int` ([evidence](decision-log-d0009.md#evidence)).
- Upstream report: not filed; [the draft](compiler-bugs/d0009.json)
  awaits the human.

### D-0010: one-element arrays compare equal beside a printing destructor (provisional)

- Date: 2026-11-21
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Program: `tests/conformance/arrays/compare_beside_printing_deinit.mojo`
- Compiler: an optimized build compares two one-element arrays as equal
  when a struct's `__deinit__` prints ([detail](decision-log-d0010.md)).
- Model: compares the elements.
- Classification: compiler bug, ruled by the human on 2026-11-21 (#235),
  provisional.
- Decision and rationale: the fixed compiler compares the elements, as
  `-O0` and every control do ([evidence](decision-log-d0010.md#evidence)).
- Upstream report: not filed; [the draft](compiler-bugs/d0010.json)
  awaits the human.

### D-0011: a getter-and-setter subscript that decides `and`/`or` calls its getter twice (provisional)

- Date: 2026-11-21
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: six in `tests/conformance/`, listed on
  [the detail page](decision-log-d0011.md#programs).
- Compiler: when a struct declares `__getitem__` and `__setitem__`, a
  subscript `w[i]` on the left of `and` or `or` that decides calls the
  getter twice, and keeps the index's values alive for the second call
  even when it does not decide ([detail](decision-log-d0011.md#compiler)).
- Model: calls the getter once, with the destroy order of the same struct
  without `__setitem__`.
- Classification: compiler bug, ruled by the human on 2026-11-20 (#211);
  its two side effects, the destroy order and the consumed index, ruled
  part of it on 2026-11-21. The ruling is provisional, until the human
  has discussed it with Modular.
- Decision and rationale: the fixed compiler does what it does for the
  same struct without `__setitem__`, since `and` and `or` never write
  ([evidence](decision-log-d0011.md#evidence)).
- Upstream report: not filed; [the draft](compiler-bugs/d0011.json)
  awaits the human.

### D-0012: an assignment whose value is the target itself destroys the old value first (provisional)

- Date: 2026-11-21
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: six in `tests/conformance/structs/`, `assign_target_*`,
  listed on [the detail page](decision-log-d0012.md#programs).
- Compiler: in `o = o`, or `b = a and b` where `b` decides, it destroys
  the target's old value before it copies it, and reads the destroyed
  value; its default level and `-O0` print different values
  ([detail](decision-log-d0012.md#compiler)).
- Model: copies the value, then destroys the old one.
- Classification: compiler bug, for the whole family, the rows where the
  levels agree included; ruled by the human on 2026-11-21 (#248),
  provisional.
- Decision and rationale: the fixed compiler destroys the old value at
  its last use, as the pin does for any other target, at every level; a
  target that is an operand and decides is copied, then its old value is
  destroyed ([evidence](decision-log-d0012.md#evidence)). The model did
  so already.
- Upstream report: not filed; [the draft](compiler-bugs/d0012.json)
  awaits the human.

### D-0013: arrays of arrays of one-element arrays compare wrongly at -O3 (provisional)

- Date: 2026-11-21
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Program: `tests/conformance/arrays/compare_deep_one_element.mojo`
- Compiler: at the default level, `-O3`, `e > z` is `False` for
  `e = [[[1]]]` and `z = [[[0]]]` when another comparison of the same
  arrays is printed with it; `-O0`, `-O1` and `-O2` print the right `True`
  ([detail](decision-log-d0013.md#compiler)).
- Model: compares the elements, and prints `True False`.
- Classification: compiler bug, ruled by the human on 2026-11-21 (#257),
  provisional. It is a sibling of D-0010, with no printing destructor.
- Decision and rationale: the fixed compiler compares the elements one by
  one, as `-O0`, `-O1` and `-O2` do
  ([evidence](decision-log-d0013.md#evidence)).
- Upstream report: not filed; [the draft](compiler-bugs/d0013.json)
  awaits the human.

### D-0014: a wrong-length literal under a short-circuited `or` runs at -O1 and above (provisional)

- Date: 2026-11-26
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: three in `tests/conformance/arrays/`, `or_unevaluated_*`,
  and ten corpus programs, listed on [the detail page](decision-log-d0014.md#programs).
- Compiler: `var t = True; print(t or ([1] != [[1, 2, 3]]))` runs and
  prints `True` at `-O1`, `-O2` and `-O3`, the default; `-O0` rejects it
  with "expected 1 elements in the SIMD list literal, found 3"
  ([detail](decision-log-d0014.md#compiler)).
- Model: rejects it (`noMatchingInit`).
- Classification: compiler bug, ruled by the human on 2026-11-26 (#324),
  provisional.
- Decision and rationale: the fixed compiler rejects it at every level,
  as `-O0` does and as every level rejects the comparison alone
  ([evidence](decision-log-d0014.md#evidence)). The model did so already.
- Upstream report: not filed; [the approved draft](compiler-bugs/d0014.json)
  awaits the human.

### D-0015: a `while` loop that reassigns what its test reads destroys values twice (provisional)

- Date: 2026-12-01
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Program: none in the suite; the reproducer is on
  [the detail page](decision-log-d0015.md#programs).
- Compiler: when the body assigns `a` and only the loop test reads it,
  each new value is destroyed right after the assignment and again after
  the body, at the default level and `-O0`
  ([detail](decision-log-d0015.md#compiler)).
- Model: destroys each value once, after the test's last read of it.
- Classification: compiler bug, ruled by the human on 2026-12-01 (#398),
  provisional.
- Decision and rationale: the fixed compiler destroys each value once, as
  the pin does when the body also reads `a`
  ([evidence](decision-log-d0015.md#evidence)). The model did so already.
- Upstream report: not filed; the approved draft is in
  [compiler-bugs/d0015.json](compiler-bugs/d0015.json), for the human.

### D-0016: a `@fieldwise_init` struct whose `__init__` takes a `mut` field crashes the compiler (provisional)

- Date: 2026-12-02
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Program: none in the suite; the reproducer and its variants are on
  [the detail page](decision-log-d0016.md#programs), and `#guard` tests
  in `lean/MojoGrimoireTest/Parse/FieldwiseRepeat.lean` pin them.
- Compiler: crashes, "Crash resolving decl body", when the explicit
  `__init__` repeats the fields' types with `mut`, and every field is an
  `Int`, a `Bool` or `None` ([detail](decision-log-d0016.md#compiler)).
- Model: rejects it as `duplicate`.
- Classification: compiler bug, ruled by the human on 2026-12-02 (#423),
  provisional.
- Decision and rationale: the fixed compiler reports "'S' has an
  explicitly declared fieldwise initializer", as the pin does for `imm`
  and `var` ([evidence](decision-log-d0016.md#evidence)).
- Upstream report: not filed; the approved draft is in
  [compiler-bugs/d0016.json](compiler-bugs/d0016.json), for the human.

### D-0017: a list element passed mutably beside its `read` list is accepted (provisional)

- Date: 2026-12-04
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Program: none in the suite ([reproducers](decision-log-d0017.md#programs)).
- Compiler: accepts `bump(xs[0], xs)`, the element `mut` or through a
  mutable-origin `ref`, the list `read`; the callee's read of the list
  misses its write at -O3, not at -O0 ([detail](decision-log-d0017.md#compiler)).
- Model: rejects the `mut` form; it cannot parse origin parameters yet.
- Classification: compiler bug, ruled by the human on 2026-12-04 (#557),
  provisional.
- Decision and rationale: the fixed compiler rejects both, as it does an
  array element beside its array
  ([evidence](decision-log-d0017.md#evidence)). The model must reject the
  `ref` form once it parses it (#557).
- Upstream report: not filed; [the draft](compiler-bugs/d0017.json)
  awaits the human.
