import MojoGrimoireProofsTest.Soundness.Fragments

/-!
Counts, for each soundness fragment of
`MojoGrimoireProofsTest.Soundness.Fragments.registry`, the programs of the
conformance suite, `tests/conformance/`, that it covers: those that parse,
are in the fragment and are accepted. It also gives the number in the
fragment, accepted or not. A PR that widens a fragment gives the counts of
the fragment and of its new version
(`docs/decisions/lean-model-trust.md#widening-a-fragment`). Run it from
`proofs/` after `scripts/build-proofs.sh`:

```sh
lake env lean ../scripts/fragment_counts.lean
```

It lies outside `proofs/`, as `proof_trust_audit.lean` lies outside `lean/`,
so the build neither builds nor runs it.
-/

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoireTest.Soundness.Fragments

#eval show IO Unit from do
  let dir : System.FilePath := "../tests/conformance"
  let files := (← dir.walkDir).filter (·.extension == some "mojo")
  let mut covered := registry.map fun _ => (0, 0)
  let mut parsed := 0
  for file in files do
    let .ok p := parse (← IO.FS.readFile file) | continue
    parsed := parsed + 1
    let accepted := checkProgram p matches .ok ()
    covered := (covered.zip registry).map fun ((c, i), (_, test)) =>
      if test p then (if accepted then c + 1 else c, i + 1) else (c, i)
  IO.println s!"{files.size} conformance programs with a file of their own, {parsed} of which parse"
  for ((c, i), (name, _)) in covered.zip registry do
    IO.println s!"{name}: {c} covered (in the fragment and accepted), {i} in the fragment"
