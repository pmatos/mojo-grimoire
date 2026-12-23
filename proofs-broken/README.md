# Proofs that no longer hold

These are the parts of the soundness proofs that do not build against
today's model. No build reads this directory. The proofs that do hold are
in [`proofs/`](../proofs/), which the nightly workflow `proofs.yml` builds
(ADR-2026-12-13-1321).

A file here has the path of its module under `proofs/`. A module that holds
in part is split: `proofs/` has the declarations that hold, and the file
here has the others, with the module's opening comment, its namespaces and
its `open` lines repeated. A module that has nothing left to build is here
whole. The split of 2026-12-23 compared the proofs with the model at
83c6fa3b. The last commit at which all of them held is bff26822; read a
proof there, beside the model that it was written for, before repairing it.

A declaration is here for one of two reasons: its own statement or proof
fails, or it rests on another one that is here. To repair one:

1. Repair what it rests on first.
2. Move its text back to its module in `proofs/`, in its old place, and
   delete it here. Delete the file once it holds no declaration.
3. Run `scripts/build-proofs.sh`.

When a change to the model breaks a proof in `proofs/`, the nightly run
fails. Repair the proof, or move it here with everything that rests on it.
Never weaken a statement to make its proof pass.
