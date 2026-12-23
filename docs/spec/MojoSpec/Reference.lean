import VersoManual
import MojoGrimoire.Reference
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section on the reference version, which renders
`MojoGrimoire.Reference` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The reference version: readable blocks" =>

:::moduleDocs
:::

Mojo has no written specification. This specification describes Mojo as
the open-source Mojo compiler implements it at one version, the reference
version.

:::readable MojoGrimoire.MojoVersion
*Definition: a Mojo version.* A version $`v` is a tuple of natural numbers
$`(\mathit{major}, \mathit{minor}, \mathit{patch})`, written
$`\mathit{major}.\mathit{minor}.\mathit{patch}`, with an optional nightly
stamp $`d`, written $`\mathit{major}.\mathit{minor}.\mathit{patch}.\mathrm{dev}d`.
With a stamp, it names the nightly build of that release made on the date
the stamp begins with, such as 1.4.0.dev2026121305, which comes before the
release 1.4.0 itself.
:::

:::readable MojoGrimoire.referenceMojo (pin := MojoGrimoire.MojoVersion)
*Definition: the reference version.* The reference version is
$$`v_{\mathrm{ref}} = 1.4.0.\mathrm{dev}2026121305`

This specification describes Mojo as the open-source Mojo compiler of this
nightly implements it. A new reference version changes this definition,
and the specification is checked again against the compiler of that
version.
:::

Each floating-point operation rounds its own result: `a * b + c` rounds the
product and then the sum. The compiler does so when it is given
`--fp-mode contract=off`. By default its optimizer may merge a product and a
sum into one operation that rounds once, and the last digit can then differ
from the result described here.

```pins
MojoGrimoire.MojoVersion 6034071841426746647

MojoGrimoire.referenceMojo 10301073786343491161
```
