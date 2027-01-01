/-!
What a pipe holds, and how much fits (#2509). The system keeps it in pages, as Linux does.
-/

namespace MojoGrimoire.Core

/-- The bytes of a page of a pipe. -/
def pipePage : Nat := 4096

/-- The most pages that a pipe has. -/
def pipePages : Nat := 16

/-- A pipe: the bytes that nobody has read yet, and the pages that they are in, the first one
first. A page is where its bytes end, and how many of them are left. -/
structure Pipe where
  held : ByteArray := .empty
  pages : List (Nat × Nat) := []
  deriving DecidableEq

/-- The pipe `p` with `bytes` at its end, unless the write would have to wait for room. The bytes that
fill no whole page go to the last page if there is room, and all others to new pages. -/
def Pipe.put (p : Pipe) (bytes : ByteArray) : Option Pipe :=
  let part := bytes.size % pipePage
  let (before, joined) := match p.pages.getLast? with
    | some (stop, left) =>
      if part != 0 && stop + part ≤ pipePage then (p.pages.dropLast ++ [(stop + part, left + part)], part)
      else (p.pages, 0)
    | none => ([], 0)
  let rest := bytes.size - joined
  let sizes := List.replicate (rest / pipePage) pipePage ++ (if rest % pipePage == 0 then [] else [rest % pipePage])
  let pages := before ++ sizes.map fun n => (n, n)
  if pages.length > pipePages then none else some { held := p.held ++ bytes, pages }

/-- The pages `pages` without their first `n` bytes. A page is free once it is empty. -/
def dropFromPages (n : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (stop, left) :: rest => if n < left then (stop, left - n) :: rest else dropFromPages (n - left) rest

/-- The pipe `p` without its first `n` bytes. -/
def Pipe.drop (p : Pipe) (n : Nat) : Pipe :=
  { held := p.held.extract n p.held.size, pages := dropFromPages n p.pages }

end MojoGrimoire.Core
