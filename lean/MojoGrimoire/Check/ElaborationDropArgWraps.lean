import MojoGrimoire.Check.ElaborationDropIndexStep
import MojoGrimoire.Check.Ownership

/-!
The argument wrappings of the typing steps: an argument that the explicit
form wrapped in its inner literal's releases is checked as the literal
(`MojoGrimoire.Check.argChecked`). Reading an argument as that literal
keeps every wrapping of the source, and releases no place that the
argument did not release, so a step that tracks a wrapped operand tracks
the argument the checker reads.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab

/-- A wrapped operation that is itself no wrapper keeps its wrapper. -/
theorem literalArg_withDropsOf_other {e : Expr}
    (notDrops : ∀ inner pre early post, e ≠ .withDrops inner pre early post)
    (notList : ∀ t es, e ≠ .list t es) (pre early post : List Place) :
    literalArg (withDropsOf e pre early post) = withDropsOf e pre early post := by
  cases e with
  | withDrops inner p e q => exact absurd rfl (notDrops inner p e q)
  | list t es => exact absurd rfl (notList t es)
  | _ => simp only [withDropsOf]; split <;> simp [literalArg]

/-- A place that a literal's own releases release is released by the wrapper. -/
theorem mem_releasesIn_literalArg {e : Expr} {q : Place}
    (m : q ∈ releasesIn (literalArg e)) : q ∈ releasesIn e := by
  cases e with
  | withDrops inner pre early post =>
    cases inner with
    | list t es =>
      simp only [literalArg, releasesIn] at m ⊢
      simp_all [List.mem_append]
    | _ => simpa [literalArg] using m
  | _ => simpa [literalArg] using m

/-- Checking an argument as its inner literal releases no place it did not. -/
theorem mem_releasesIn_argChecked {load : ArgLoad} {e : Expr} {q : Place}
    (m : q ∈ releasesIn (argChecked load e)) : q ∈ releasesIn e := by
  cases load with
  | operand => simpa [argChecked] using m
  | call => exact mem_releasesIn_literalArg m
  | value => exact mem_releasesIn_literalArg m

/-- A wrapped literal is checked as its literal, whatever its drops. -/
theorem literalArg_withDropsOf_list (t : Ty) (es : List Expr) (pre early post : List Place) :
    literalArg (withDropsOf (.list t es) pre early post) = .list t es := by
  simp only [withDropsOf]
  split <;> rfl

/-- Checking an argument as its inner literal keeps its wrapping: only a
wrapped list literal changes, and its inner is a literal. -/
theorem wraps_literalArg {e e' : Expr} (w : Wraps e e') :
    Wraps (literalArg e) (literalArg e') := by
  cases w with
  | int k => exact Wraps.int k
  | bool b => exact Wraps.bool b
  | str t => exact Wraps.str t
  | place h => exact Wraps.place h
  | transfer h => exact Wraps.transfer h
  | copy h =>
    rename_i p q pre early post
    rw [show literalArg (.copy p) = .copy p by rfl,
      literalArg_withDropsOf_other (fun _ _ _ _ eq => by cases eq) (fun t es eq => by cases eq) pre early post]
    exact Wraps.copy h
  | call h =>
    rename_i f args args' pre early post
    rw [show literalArg (.call f args) = .call f args by rfl,
      literalArg_withDropsOf_other (fun _ _ _ _ eq => by cases eq) (fun t es eq => by cases eq) pre early post]
    exact Wraps.call h
  | method h1 h2 =>
    rename_i p q m args args' pre early post
    rw [show literalArg (.method p m args) = .method p m args by rfl,
      literalArg_withDropsOf_other (fun _ _ _ _ eq => by cases eq) (fun t es eq => by cases eq) pre early post]
    exact Wraps.method h1 h2
  | unary h c =>
    rename_i op a a' pre early post
    rw [show literalArg (.unary op a) = .unary op a by rfl,
      literalArg_withDropsOf_other (fun _ _ _ _ eq => by cases eq) (fun t es eq => by cases eq) pre early post]
    exact Wraps.unary h c
  | arith c h1 h2 c2 =>
    rename_i op a a' b b' pre early post
    rw [show literalArg (.binary op a b) = .binary op a b by rfl,
      literalArg_withDropsOf_other (fun _ _ _ _ eq => by cases eq) (fun t es eq => by cases eq) pre early post]
    exact Wraps.arith c h1 h2 c2
  | logic c h1 h2 =>
    rename_i op a a' b b' pre post
    rw [show literalArg (.binary op a b) = .binary op a b by rfl,
      literalArg_withDropsOf_other (fun _ _ _ _ eq => by cases eq) (fun t es eq => by cases eq) pre [] post]
    exact Wraps.logic c h1 h2
  | intList h => exact Wraps.intList h
  | list ht h =>
    rename_i t es es' pre early post
    rw [show literalArg (.list t es) = .list t es by rfl,
      literalArg_withDropsOf_list t es' pre early post]
    exact Wraps.list (pre := []) (early := []) (post := []) ht h
  | listInit h =>
    rename_i u es es' pre early post
    rw [show literalArg (.listInit u es) = .listInit u es by rfl,
      literalArg_withDropsOf_other (fun _ _ _ _ eq => by cases eq) (fun t es eq => by cases eq) pre early post]
    exact Wraps.listInit h
  | temp h => exact Wraps.temp h
  | funRef f => exact Wraps.funRef f
  | callValue h1 h2 =>
    rename_i t c c' args args' pre early post
    rw [show literalArg (.callValue t c args) = .callValue t c args by rfl,
      literalArg_withDropsOf_other (fun _ _ _ _ eq => by cases eq) (fun t es eq => by cases eq) pre early post]
    exact Wraps.callValue h1 h2

/-- Checking an argument as its inner literal keeps its wrapping. -/
theorem wraps_argChecked (load : ArgLoad) {e e' : Expr} (w : Wraps e e') :
    Wraps (argChecked load e) (argChecked load e') := by
  cases load with
  | operand => exact w
  | call => exact wraps_literalArg w
  | value => exact wraps_literalArg w


end MojoGrimoire.Check.TypeCleanup
