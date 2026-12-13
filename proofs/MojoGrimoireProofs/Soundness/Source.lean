import MojoGrimoire.Elab.Source
import MojoGrimoire.Soundness.Statement

/-!
The soundness obligation applies to source programs accepted by the
checker. The interpreter runs the program obtained by elaborating that
source once. Fragments restrict only the source syntax and use exactly the
same acceptance and execution as the whole-language statement.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

/-- Every accepted source in the fragment has a permitted outcome when
its elaboration runs, at every amount of fuel. -/
def SoundOnSource (fragment : Program → Prop) : Prop :=
  ∀ p : SourceProgram, fragment p.core → checkProgram p.core = .ok () →
    ∀ fuel, Allowed (runMain (elaborateSource p).core fuel)

/-- The soundness obligation of the entire source language. -/
abbrev SourceSoundness : Prop := SoundOnSource (fun _ => True)

/-- The source-typed statement and the original core statement agree
when the latter ranges over precisely the source programs of the fragment. -/
theorem soundOnSource_iff (fragment : Program → Prop) :
    SoundOnSource fragment ↔ SoundOn (fun p => p.IsSource ∧ fragment p) := by
  constructor
  · intro sound core member accepted fuel
    exact sound ⟨core, member.1⟩ member.2 accepted fuel
  · intro sound p member accepted fuel
    exact sound p.core ⟨p.source, member⟩ accepted fuel

end MojoGrimoire.Soundness
