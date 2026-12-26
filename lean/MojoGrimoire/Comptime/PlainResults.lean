import MojoGrimoire.Comptime.Request

/-!
Functions that return a reference, given in brackets where a plain result is expected (#934).

`apply[h: def(ref s: S) thin -> Int]` takes a function that returns `ref[s.n] Int`. A call of `h`
gives a copy of what the reference refers to, so the argument may die before the result is used. The program
has a function that makes this copy, and a call of `h` calls it.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- The function that a call of the function `g` calls, where `g` is a value of compile time of the type `t`:
`g` itself, or one that returns a copy of its result when `g` returns a reference and `t` says none. -/
def plainlyCalled (g : Name) (t : Ty) : M Name := do
  let .fn _ u _ := t | return g
  let st ← get
  let some fd := findFun st.out g | return g
  if fd.origin.isNone || (referenceResult? u).isSome then return g
  let f := s!"{g}__plain"
  unless (findFun st.out f).isSome do
    let give (p : Param) : Expr := if p.conv == .owned then .transfer (.var p.name) else .place (.var p.name)
    -- The value is copied, also when only `.copy()` copies it.
    let call : Expr := .call g (fd.params.map give)
    let made := { fd with name := f, origin := none, body := [.ret (some (if u matches .struct _ | .list _ | .array .. then .copy (.deref "$refCalled" call) else call))] }
    modify fun st => { st with
      out := { st.out with
        funs := st.out.funs ++ [made]
        order := if st.checking then st.out.order ++ [.func st.out.funs.length] else st.out.order } }
  return f

end MojoGrimoire.Comptime
