import MojoGrimoire.Comptime.Declared

/-!
The signatures that hold compile-time code, which something may need before their turn.

The type of an expression or the value of a constant may need the signature of a
declaration that stands later in the file. So each such signature waits until something
needs it, a constant, a field or another signature, or until its turn. The turn of those
that ask for the type of an expression comes last, and those that need one another
have an error (`tests/sweep/type-of/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The method `fd` of the struct `s` with its receiver of the type `Self`. -/
def ofSelf (s : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p =>
      if p.name == "self" && p.ty == .struct s then { p with ty := .struct "Self" } else p }

/-- The declaration `o` of the index `index` of the struct `owner`, or of the file, as one that waits. -/
def Own.unread (o : Own) (owner : Option Name) (index : Nat) : Unread :=
  { owner, index, source := o.source, key := o.key, name := o.name, sig := o.sig, params := o.params }

/-- Whether the signature of `o` is read before anything needs it: it holds no compile-time code. -/
def Own.isPlain (o : Own) : Bool := plainSignature o.source && !asksInSignature o.source

/-- Takes the declaration `key` off those that wait. -/
def endWait (key : Name) : M Unit := modify fun st => { st with unread := st.unread.filter (·.key != key) }

/-- Lets the signature of `u` wait until something needs it. -/
def wait (u : Unread) : M Unit := do
  endWait u.key
  modify fun st => { st with unread := st.unread ++ [u] }

/-- The signature of `u`, with a stub for its body. -/
def signatureOf (r : Reader) (u : Unread) : M FunDecl := do
  let some s := u.owner | do
    let facts ← signatureFacts r u.key u.params u.sig
    noteWhole facts
    stub r u.params { u.source with name := u.name } (.func u.index) facts
  let st ← get
  let facts ← signatureFacts r s (((st.structs.lookup s).map (·.2)).getD []) ((signature? st.source s).getD {})
  let names := u.params ++ [("Self", Meaning.type (.struct s))]
  let facts ← signatureFacts r u.key names u.sig facts
  stub r names { ofSelf s u.source with name := u.name } (.method s u.index) facts

/-- Puts the signature `fd` of `u` in the program. A method that is not there yet comes last. -/
def placeSignature (u : Unread) (fd : FunDecl) : M Unit := do
  endWait u.key
  let put (fds : List FunDecl) : List FunDecl :=
    if fds.any (·.result == unreadResult u.key) then fds.map fun g => if g.result == unreadResult u.key then fd else g else fds ++ [fd]
  modify fun st => { st with out := match u.owner with
    | none => { st.out with funs := st.out.funs.set u.index fd }
    | some s => { st.out with structs := st.out.structs.map fun sd => if sd.name == s then { sd with methods := put sd.methods } else sd } }

/-- The state with `f` applied to what waits as `u`. -/
def State.withUnread (st : State) (u : Unread) (f : Unread → Unread) : State :=
  { st with unread := st.unread.map fun v => if v.key == u.key then f v else v }

/-- Forgets the errors of what waits, since more is known now. -/
def retryUnread : M Unit := modify fun st => { st with unread := st.unread.map ({ · with why := none }) }

/-- Reads the signature of `u` if it still waits. One with an error goes on waiting, with that error. Once one is
read, the others may go on. -/
def readUnread (r : Reader) (u : Unread) : M Unit := do
  let st ← get
  unless st.unread.any fun v => v.key == u.key && !v.isOpen && v.why.isNone do return
  let failed (why : CheckError) : M Unit := set (st.withUnread u ({ · with why := some why }))
  match (do placeSignature u (← signatureOf r u) : M Unit).run (st.withUnread u ({ · with isOpen := true })) with
  | .ok ((), after) => match (after.marks.take (after.marks.length - st.marks.length)).getLast? with
    | none =>
      set after
      retryUnread
    | some (_, why) => failed why
  | .error (.rejected why) => failed why.error
  | .error _ => pure ()

/-- Reads the signatures that wait of the methods which the language calls without their names, such as `__call__`,
`__bool__` or `__lt__`, round after round until no more is known of them. One read for nothing changes nothing. Their
own expressions read none of these in turn (`State.implying`): the rounds do. -/
def readImplied (r : Reader) : Nat → M Unit
  | 0 => pure ()
  | n + 1 => do
    let waiting : M (List Unread) := return (← get).unread.filter fun u => !u.isOpen && u.source.name.startsWith "__"
    let us ← waiting
    for u in us do
      modify (·.withUnread u ({ · with why := none }))
      readUnread r u
    if (← waiting).map (·.why) != us.map (·.why) then readImplied r n

/-- Reads the signatures that wait of what the expression `e` may call: that which it names, and, unless it is one
word, the methods that it may call without their names. -/
def readNeeded (r : Reader) (e : Expr) : M Unit := do
  let st ← get
  if st.unread.isEmpty then return
  unless st.unread.any (·.isOpen) do retryUnread
  let text := Print.exprText 0 e
  let words := nameWords text
  for u in st.unread do
    if words.contains u.source.name then readUnread r u
  if !st.implying && text.any fun c => !(c.isAlphanum || c == '_') then
    modify ({ · with implying := true })
    readImplied r (2 * st.unread.length + 1)
    modify ({ · with implying := false })

/-- Reads the signatures that still wait. Those that nothing makes right keep their errors, and none of
them sees the others. -/
def readRest (r : Reader) : Nat → M Unit
  | 0 => pure ()
  | n + 1 => do
    retryUnread
    let us := (← get).unread
    if us.isEmpty then return
    us.forM (readUnread r)
    if (← get).unread.length < us.length then return ← readRest r n
    let read ← us.mapM fun u => do
      modify (·.withUnread u ({ · with isOpen := true }))
      let fd ← signatureOf r u
      modify (·.withUnread u ({ · with isOpen := false }))
      pure (u, fd)
    for (u, fd) in read do placeSignature u fd

end MojoGrimoire.Comptime
