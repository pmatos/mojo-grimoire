# References

Issue #37 widens the proved fragment to references, and with the rest of
epic #30 to the whole language. The work lands as a sequence of PRs, planned
on #37. This page records what each PR proves.

## Step 1: references point into their origins

The checker gives each `ref` binding its origins, the places it may point
into, and checks initialization, invalidation and exclusivity against them.
The run binds it to one reference, a location and a path. Every later step
needs the two to agree, and step 1 proves it, for every place of the
language, at every fuel and from every machine. It admits no new program:
the fragments and their theorems are unchanged.

- **What lies at a place** (`At`, module `RefPlaces`). A reference lies at a
  place when it starts from the binding of the place's variable and takes a
  step for each field and for each element. The value of an index decides
  only which element. The one element of an `Int` is the `Int` (#127), so
  its index takes no step.
- **Every located reference lies at its place** (`placeRef_at`), whatever
  its indices run.
- **The agreement** (`RefFrame`, module `RefOrigins`) has two parts:
  - each origin starts from a variable in scope that is no reference
    (`Rooted`, module `Check/RefFacts`);
  - each reference is bound, in the run, to a reference that lies at one of
    its origins.
- **The main result** (`placeRef_origins`): locating a place gives a
  reference that lies at one of the places that `resolvePlace` gives for it.
  The place may be reached through any chain of references.
- **A binding keeps the agreement** (`refDecl_frame`), when checking the
  indices of its place keeps the names, types and access of the variables.
  A place of fields alone has no index, so the condition holds
  (`refFields_frame`).
- **What the checker does** is stated beside it, in `Check/RefFacts`
  (#527): what an accepted `ref` binding to a place adds to
  the state (`refPlace_ok`), and that a read through a reference needs it
  valid and its origins initialized (`readAlias_ok`).

### What the agreement does not say

- **It does not say that a value is there.** The compiler and the model
  accept `ref r = xs[2]` followed by `xs.pop()`, as long as `r` is not used
  again, and the path of `r` then names no element. So no invariant may
  claim that every reference in scope resolves. The claim holds only for a
  reference that the checker has not recorded as invalidated and whose
  origins are initialized, which is what `readAlias_ok` gives at a read.
- **It leaves out references that may point into a temporary.** Their
  origins leave the temporary out (#80), so where they point needs the
  hidden variables of elaboration. A later step of #37 covers them.
- **It says nothing of two references being apart.** That needs the types of
  the values on the way, since the checker compares shapes.

### Tests

`MojoGrimoireTest/Soundness/RefOrigins.lean` derives the agreement for
`ref r = x` followed by `ref q = r`, and pins four programs whose outcomes
are the reference compiler's: a chain of references changed through a `mut`
argument, an index read once, when its reference is bound, a reference left
unused after `pop`, and the same reference used after `pop`, which is
rejected.
