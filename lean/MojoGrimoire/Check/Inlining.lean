import MojoGrimoire.Check.Decorators
import MojoGrimoire.Check.Phase

/-!
Functions that call themselves though they are always inlined, and exported
functions (#1819).

A function that is always inlined has its body put where it is called, which
has no end when such functions call each other in a circle. Every function on
the circle must be one of them, and only what a program can reach counts. An
exported function has a symbol of its own, so it is compiled whether or not
`main` calls it, and no two symbols are the same.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The bodies of a program, each by its place, with what its instantiation
records. -/
abbrev InstBodies := List (Name × Thunk (Except CheckError (List InstEvent)))

/-- The decorators of the body at the place `w`. The last of the initializers
of a struct is at `S.__init__`, and the ones before it at `S.__init__$1` and
on, while each has its decorators under its number in the order written. -/
def placeDecorators (prog : Program) (bodies : InstBodies) (w : Name) : List Decorator :=
  if prog.decorators.isEmpty then [] else
  let init := baseName w
  if init.endsWith ".__init__" then
    let n := (bodies.filter fun (x, _) => x != init && baseName x == init).length
    let i := ((List.range n).find? fun i => overloadName init (i + 1) == w).getD n
    decoratorsOf prog (overloadName init i)
  else decoratorsOf prog w

/-- The functions of `ws` that `calls` says call one of `ws`, and so on `n`
times: with `n` the number of the functions, those that reach a circle. -/
def circling (calls : Name → List Name) : Nat → List Name → List Name
  | 0, ws => ws
  | n + 1, ws => circling calls n (ws.filter fun w => (calls w).any ws.contains)

/-- Rejects a circle of calls among the functions `visited` that are all
always inlined, given the calls that `bodies` record. -/
def checkInlining (prog : Program) (bodies : InstBodies) (visited : List Name) : Except Rejection Unit :=
  let inlined := visited.filter fun w => alwaysInlined (placeDecorators prog bodies w)
  let calls (w : Name) : List Name :=
    let events := ((bodies.find? (·.1 == w)).bind fun b => b.2.get.toOption).getD []
    events.filterMap fun
      | .call c => some c
      | .fail _ => none
  match circling calls inlined.length inlined with
  | [] => pure ()
  | w :: _ => throw ⟨w, .unclassed "a function that is always inlined and calls itself"⟩

/-- The exported functions and methods of a program, by their places, each
with its symbol: the one that `@export` gives, or its own name. A method of
an instance of a generic struct is none. -/
def exports (prog : Program) : List (Name × String) :=
  prog.decorators.filterMap fun (w, ds) =>
    if w.contains '[' then none else
    match ds.find? (·.name == "export") with
    | some ⟨_, some [.text s]⟩ => some (w, s)
    | some _ => some (w, ((baseName w).splitOn ".").getLast?.getD w)
    | none => none

/-- Rejects two exported functions of one symbol, and one with the symbol of
`main` that is not `main`. -/
def checkExports (es : List (Name × String)) : Except Rejection Unit :=
  match es with
  | [] => pure ()
  | (w, s) :: rest =>
    if rest.any (·.2 == s) || (s == "main" && w != "main") then
      throw ⟨w, .unclassed s!"two exported functions with the symbol `{s}`"⟩
    else checkExports rest

end MojoGrimoire.Check
