import MojoGrimoire.Parse.Monad
import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.RefCalls

/-!
Views of no elements (#1822).

`Span[T, o]()` is a view with nothing in it, and so is `{}` where such a type is expected. No value tells
its origin, so the type must name it. The view starts at the pointer to nothing (`danglingPointer`), and is as good as
any other: it has a length, it can be compared, and a loop over it takes no step. `StringSpan[ImmStaticOrigin]()` is the
empty text.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The view of no elements of the type `t`, if `t` is one of views that names its origin, or says that it is the one of
memory that no variable holds. -/
def emptyView? (t : Ty) : Option Expr :=
  let made (u : Ty) (k : PointerKind) (o : PointerOrigin) : Expr :=
    .method (.deref "$refPointer" (danglingPointer (.listIter u (.pointer k o)))) spanMethod [.int 0]
  match t with
  | .listIter (.struct "$text") _ | .listIter _ (.held _ .open) => none
  | .listIter u (.held k o) => some (.list t [heldView (made u k o)])
  | .listIter u (.view .changing) => some (made u .changing .untracked)
  | .listIter u (.view .reading) => some (made u .reading .untracked)
  | t => if t == staticText then some (staticOf (.str "")).1 else none

/-- The view of no elements that `t()` makes, and what follows it, if the state `st` after the type `t` starts with `()`.
A plain view is made only where the type named its origin. -/
def emptyCall? (t : Ty) (st : PState) : Option (Expr × PState) := do
  guard ([.sym "(", .sym ")"].isPrefixOf (st.toks.take 2 |>.map (·.tok)))
  guard (!(t matches .listIter _ (.view _)) || st.viewOrigin.isSome)
  let e ← if t == .struct "StaticString" then some (.call "StaticString" []) else emptyView? t
  return (e, { st with toks := st.toks.drop 2 })

/-- Reads `Span[T, o](unsafe_ptr=p, length=n)`, or `Span[T, o]()` (`emptyCall?`), where `type` reads the type and
`args` the arguments, when that is what comes next. -/
def viewFrom? (type : P Ty) (args : P (List Expr)) : P (Option Expr) := do
  let .ok (t@(.listIter _ kind), rest) := type.run (← get) | return none
  if let some (e, after) := emptyCall? t rest then
    set after
    return some e
  let reads ← match kind with
    | .view access => pure (access == .reading)
    | .held k _ => pure (k == .reading)
    | _ => return none
  unless [.sym "(", .ident "unsafe_ptr"].isPrefixOf (rest.toks.map (·.tok) |>.take 2) do return none
  set rest
  let _ ← next
  let view := Expr.call "Span" (← args)
  if kind matches .held _ .any then return some (.list t [heldView view])
  if reads then return some (.method (← callPlace view) "$reading" []) else return some view

end MojoGrimoire.Parse
