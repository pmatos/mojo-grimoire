import MojoGrimoire.Comptime.SeenMembers
import MojoGrimoire.Comptime.LibraryMembers

/-!
The members of an extension that a struct could not declare itself (#2503).

The language checks a method of an extension as a free function. Its first parameter may have any type, and an
initializer may be a static method. A call of such a method on a value passes the value first and fits when
the parameter takes it. The struct has these methods as static ones (`MojoGrimoire.Parse.joinedMember`). Its own
`copy`, and those of its members that a constant of an earlier extension hides, are told apart here too.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The name of what stands for the type of the receiver in a call that this pass makes. -/
def ownerName : Name := "$owner"

/-- The call of the static method `m` of the struct `x` with `args`. -/
def staticCall (r : Reader) (sc : Scope) (x m : Name) (args : List Expr) : M Expr :=
  r.expr { sc with names := (ownerName, .type (.struct x)) :: sc.names } (.method (.var ownerName) m args)

/-- The struct of the program that the type `t` is of, as the program writes it. -/
def writtenStruct? (t : Option Ty) : M (Option (Name × StructDecl)) := do
  let some (.struct x) := t | return none
  let some (s, _) := (← get).structs.lookup (heldStruct x) | return none
  return (← sourceStruct? s).map (x, ·)

/-- The methods named `m` of the struct `sd`, each with its key and whether it is free: one whose first parameter
does not take the struct. -/
def freeMethods (source : Program) (sd : StructDecl) (m : Name) : List (Name × FunDecl × Bool) :=
  ((sd.methods.filter (·.name == m)).zipIdx).map fun (fd, i) =>
    let key := overloadName (sd.name ++ "." ++ m) i
    (key, fd, ((source.decorators.lookup key).getD []).any fun d => d.name == extensionDecorator && (d.args.getD []).length > 1)

/-- Those of `freeMethods` that the body being read sees. -/
def seenMethods (sd : StructDecl) (m : Name) : M (List (Name × FunDecl × Bool)) := do
  let st ← get
  pure <| (freeMethods st.source sd m).filter (!st.hides ·.1)

/-- The call of the method `m` of `p` with `args` when it is a free one, or when no declaration of that name is the only one
that fits. -/
def freeCall? (r : Reader) (sc : Scope) (p : Place) (m : Name) (args : List Expr) : M (Option Expr) := do
  let source := (← get).source
  if !source.structs.any fun sd => (freeMethods source sd m).any (·.2.2) then return none
  if (← r.known sc p) matches some (.type _) then return none
  let some (x, sd) ← writtenStruct? (← receiverTy r sc p) | return none
  let ms ← seenMethods sd m
  if !ms.any (·.2.2) then return none
  let types ← args.mapM (typeOf sc ·)
  let st ← get
  let own := ms.filter fun (key, fd, free) => !free && takesArguments st key fd 1 args types
  let outer := ((st.structs.lookup (heldStruct x)).map (·.2)).getD []
  let free ← ms.filterM fun (key, fd, free) => do
    if !free || !takesArguments st key fd 0 (.bool true :: args) (none :: types) then return false
    if own.isEmpty then return true
    let some q := fd.params.head? | return false
    return (← r.ty { names := ("Self", .type (.struct x)) :: outer, within := declScope key, static := true } q.ty) == .struct x
  if free.isEmpty && ms.any (!·.2.2) then
    -- One without a receiver is none that a value has, though it takes the same arguments.
    if own.isEmpty || !ms.any fun (key, fd, free) => free && takesArguments st key fd 0 args types then return none
    return some (← staticCall r sc x m (placeArgument p :: args))
  if !free.isEmpty && !own.isEmpty then return some (← erroneous sc (.ambiguousCall m))
  return some (← staticCall r sc x m (placeArgument p :: args))

/-- The value that a free initializer of an extension of the struct `t` makes of `args`. A call that fits both the
initializer of all fields and one that an extension gives with the same parameters is ambiguous. -/
def freeInit? (r : Reader) (sc : Scope) (t : Ty) (args : List Expr) : M (Option Expr) := do
  let source := (← get).source
  let some (x, sd) ← writtenStruct? (some t) | return none
  let inits := ((sd.replacedInits ++ sd.init.toList).filter (·.name == "__init__")).zipIdx
  let unseen := (← get).unseen
  if sd.fieldwiseInit && args.length == sd.fields.length && inits.any fun (fd, i) =>
      (source.extensionOf (overloadName (sd.name ++ ".__init__") i)).any (!unseen.contains ·) && repeatsFieldwise sd fd then
    return some (← erroneous sc (.ambiguousCall "__init__"))
  let m := freeInitName source.mark
  let ms ← seenMethods sd m
  if ms.isEmpty then return none
  let types ← args.mapM (typeOf sc ·)
  let st ← get
  if !ms.any fun (key, fd, _) => takesArguments st key fd 0 args types then return none
  return some (← staticCall r sc x m args)

/-- The call with `args` of the method `m` of `p` where the language makes one for the struct and an extension has one too:
that is ambiguous when the struct has the trait and both fit. -/
def besideMade? (r : Reader) (sc : Scope) (p : Place) (m : Name) (args : List Expr) : M (Option Expr) := do
  let source := (← get).source
  let some trait := madeMethods.lookup m | return none
  let own := besideMadeName source.mark m
  if !source.structs.any (·.methods.any (·.name == own)) then return none
  let some (_, sd) ← writtenStruct? (← receiverTy r sc p) | return none
  if !sd.methods.any (·.name == own) then return none
  if args.length == (if m == "copy" then 0 else 1) && (boundNames source (source.structs.length + 1) sd.conformances).contains trait then
    return some (← erroneous sc (.ambiguousCall m))
  return some (← r.expr sc (.method p own args))

/-- The error of a use of the member `m` of `p`, called or not, that is a constant of one extension and a method of
another: the first one that the body sees is found. -/
def hiddenMember? (r : Reader) (sc : Scope) (p : Place) (m : Name) (called : Bool) : M (Option Expr) := do
  let st ← get
  let source := st.source
  let m := (memberOfView? source.mark m).getD m
  if !source.extensions.any (·.constants.contains m) then return none
  let some (_, sd) ← writtenStruct? (← receiverTy r sc p) | return none
  let seen := st.inSight (source.extensionsOf sd.name)
  let some constant := (seen.find? (·.constants.contains m)).map Extension.number | return none
  -- The second one of the name in the text has a name that nothing uses (`MojoGrimoire.Parse.extensionTokens`).
  let hidden := seen.filterMap fun e =>
    if sd.methods.any (·.name == s!"{m}{source.mark}x{e.number}") then some e.number else none
  let methods := hidden ++ ((freeMethods source sd m).filterMap fun (key, _, _) => source.extensionOf key).filter ((seen.map (·.number)).contains ·)
  if methods.isEmpty then return none
  let place (n : Nat) := seen.findIdx (·.number == n)
  let isFirst := methods.all (place constant < place ·)
  if called && isFirst then return some (← erroneous sc (.missingMethod .int "__call__"))
  if !called && !isFirst then return some (.place (.var (ambiguousName m)))
  return none

/-- The error of an operator on the value `a` whose method `m` only an extension declares, which it may not, or that no
declaration has where an extension gives the trait that asks for it. -/
def extendedOperator? (sc : Scope) (a : Expr) (m : Name) : M (Option Expr) := do
  let st ← get
  -- An extension that gives equality without its methods leaves the struct with none.
  if let some (x, sd) ← writtenStruct? (← typeOf sc a) then
    if (m == "__eq__" || m == "__ne__") && st.source.isGiven sd.name "Equatable" && !sd.methods.any (·.name == m) then
      return ← some <$> erroneous sc (.missingMethod (.struct x) m)
  let .error e := checkExtensionName { name := m, params := [], result := .noneType, body := [] } | return none
  let some t ← typeOf sc a | return none
  let ofLibrary := (st.libraryTarget? t).any fun target => !(st.libraryDecls target m).isEmpty
  let ofStruct := match ← writtenStruct? (some t) with
    | some (_, sd) => (st.source.extensionsOf sd.name).any (·.constants.contains m)
    | none => false
  if ofLibrary || ofStruct then some <$> erroneous sc e else return none

/-- The error `why`, given the struct, of a use of the value at `p` that calls the method `m`, which only extensions give that
the body being read does not see. -/
def unseenMember? (r : Reader) (sc : Scope) (p : Place) (m : Name) (why : Name → CheckError) : M (Option Expr) := do
  let st ← get
  if st.unseen.isEmpty || !(st.source.structs.any fun sd => (freeMethods st.source sd m).any (st.hides ·.1)) then return none
  if (← r.known sc p) matches some (.type _) then return none
  let some (x, sd) ← writtenStruct? (← receiverTy r sc p) | return none
  let ms := freeMethods st.source sd m
  if ms.isEmpty || !ms.all (st.hides ·.1) then return none
  match why x with
  | .unknownAttribute _ f => if sd.fields.any (·.1 == f) || sd.methods.any (·.name == f) then return none
  | _ => pure ()
  return some (← erroneous sc (why x))

/-- The error of a use of the subscript `p` of a value whose struct has a `__setitem__` that the body being read sees, and only
such a `__getitem__` that it does not. -/
def unseenGetter? (r : Reader) (sc : Scope) (p : Place) : M (Option Expr) := do
  let st ← get
  if st.unseen.isEmpty || !(st.source.structs.any fun sd => (freeMethods st.source sd "__getitem__").any (st.hides ·.1)) then return none
  let .index q _ := p | return none
  if (← r.known sc q) matches some (.type _) | some (.family ..) | some (.pack ..) then return none
  let some (_, sd) ← writtenStruct? (← receiverTy r sc q) | return none
  if (← seenMethods sd "__setitem__").isEmpty then return none
  unseenMember? r sc q "__getitem__" fun x => .missingMethod (.struct x) "__getitem__"

/-- The expression `e` where it uses a member that only an extension can declare. -/
def freeMembers (r : Reader) (sc : Scope) (e : Expr) : M (Option Expr) := do
  let st ← get
  let source := st.source
  if source.mark.isEmpty || source.decorators.isEmpty || source.extensions.isEmpty then return none
  match e with
  | .copy p => besideMade? r sc p "copy" []
  | .method p m args =>
    if let some e ← besideMade? r sc p m args then return some e
    let m := ((bracketed? (.var m)).map (·.1)).getD m
    if let some e ← hiddenMember? r sc p m true then return some e
    freeCall? r sc p m args
  | .place (.field p m) =>
    if let some e ← hiddenMember? r sc p m false then return some e
    unseenMember? r sc p "__getattr__" (.unknownAttribute · m)
  | .place p => unseenGetter? r sc p
  | .callValue _ (.place p) _ =>
    if st.unseen.isEmpty then return none
    if let .index (.field q m) _ := p then
      -- `q.m[4]()` calls the method `m`, which is no value.
      if let some (_, sd) ← writtenStruct? (← receiverTy r sc q) then if sd.methods.any (·.name == m) then return none
    unseenMember? r sc p "__call__" fun x => .missingMethod (.struct x) "__call__"
  | .binary op a _ => extendedOperator? sc a (binaryMethod op)
  | .unary op a => extendedOperator? sc a (unaryMethod op)
  | .call f args =>
    if let (some (_, op), .place p :: _) := (augOps.find? (·.1 == f), args) then
      if let some e ← unseenGetter? r sc p then return some e
      return ← unseenMember? r sc p (inPlaceMethod op) fun x => .missingMethod (.struct x) (inPlaceMethod op)
    match ← r.known sc (.var f) with
    | some (.type t) => freeInit? r sc t args
    | some .dynamic | some (.held _) => unseenMember? r sc (.var f) "__call__" fun x => .missingMethod (.struct x) "__call__"
    | _ => pure none
  | _ => pure none

end MojoGrimoire.Comptime
