import MojoGrimoire.Parse.Lexer

/-!
Compile-time members with parameters for an origin (#2047).

The trait `Iterable` asks for a member that names the iterator of a type for each
origin:

```
comptime IteratorType[mut: Bool, //, o: Origin[mut=mut]]: Iterator = It
```

Where the type that it names does not depend on the origin, as here, the member is
`It` for every one, so that the parameters, and the arguments of each use of it, say
nothing. The model reads the member without them.

A member such as `= It[o]` or `= It[Self.T, o]` names an iterator that refers to the value it walks. When
the program never asks a type for it, it only shows that the type is `Iterable`, and
the model reads `It`, which leaves the parameters open.
-/

namespace MojoGrimoire.Parse

/-- The tokens up to the bracket that closes one opened before `toks`, and those
after it. -/
def splitBracket : Nat → List Token → List Token × List Token
  | _, [] => ([], [])
  | depth, t :: rest =>
    if t.tok == .sym "]" && depth == 0 then ([], rest) else
    let depth := if t.tok == .sym "[" then depth + 1 else if t.tok == .sym "]" then depth - 1 else depth
    let (inside, after) := splitBracket depth rest
    (t :: inside, after)

/-- The parameters that the tokens in the brackets of a declaration name, each with
the name that its type starts with. -/
def bracketParams (inside : List Token) : List (String × String) :=
  let ks := inside.map (·.tok)
  (ks.zip (ks.drop 1 |>.zip (ks.drop 2))).filterMap fun
    | (.ident x, .sym ":", .ident t) => some (x, t)
    | _ => none

/-- The member that the tokens after `comptime` declare, if its parameters are origins,
and whether each may change, and what it names mentions none of them. -/
def originMember? : List Token → Option String
  | ⟨.ident x, _⟩ :: ⟨.sym "[", _⟩ :: rest => do
    let (inside, after) := splitBracket 0 rest
    let ps := bracketParams inside
    let origins := ["Origin", "MutOrigin", "ImmOrigin"]
    guard (ps.any (origins.contains ·.2) && ps.all fun (_, t) => t == "Bool" || origins.contains t)
    let named := after.takeWhile (·.tok != .newline)
    guard (named.all fun t => ps.all fun (p, _) => t.tok != .ident p)
    pure x
  | _ => none

/-- The member that the tokens after `comptime` declare, if its parameters are origins, and
whether each may change, and it names a type that takes some of these in brackets, and
otherwise only parameters of the struct. -/
def openMember? : List Token → Option String
  | ⟨.ident x, _⟩ :: ⟨.sym "[", _⟩ :: rest => do
    let (inside, after) := splitBracket 0 rest
    let ps := bracketParams inside
    let origins := ["Origin", "MutOrigin", "ImmOrigin"]
    guard (ps.any (origins.contains ·.2) && ps.all fun (_, t) => t == "Bool" || origins.contains t)
    let named := (after.takeWhile (·.tok != .newline)).map (·.tok)
    let given := (named.dropWhile (· != .sym "[")).drop 1
    guard (given.getLast? == some (.sym "]"))
    let origin (t : Tok) := ps.any fun (p, _) => t == .ident p
    guard (given.any origin && (given.zip (.sym "[" :: given)).dropLast.all fun (t, before) =>
      origin t || [.sym ",", .sym ".", .ident "Self"].contains t || before == .sym ".")
    pure x
  | _ => none

/-- The tokens `toks` where each member of `names` is declared without its parameters, and
names its type without what this takes in brackets (`openMember?`). The number bounds how
many brackets go. -/
def leaveOpen (names : List String) : Nat → List Token → List Token
  | n + 1, k :: x :: b :: rest =>
    if k.tok == .ident "comptime" && (openMember? (x :: b :: rest)).any names.contains then
      let after := (splitBracket 0 rest).2
      let named := after.takeWhile (·.tok != .sym "[")
      k :: x :: named ++ leaveOpen names n (splitBracket 0 (after.drop (named.length + 1))).2
    else k :: leaveOpen names n (x :: b :: rest)
  | _, toks => toks

/-- The members that `comptime` declares in the tokens `toks` with an open type
(`openMember?`). -/
def openMembers : List Token → List String
  | ⟨.ident "comptime", _⟩ :: rest => (openMember? rest).toList ++ openMembers rest
  | _ :: rest => openMembers rest
  | [] => []

/-- Whether the tokens `toks` ask something for its member `x`. -/
def asksMember (x : String) (toks : List Token) : Bool :=
  (toks.zip (toks.drop 1)).any fun (a, b) => a.tok == .sym "." && b.tok == .ident x

/-- The tokens `toks` with no brackets after the name of a member of `names`, where it
is declared and where it is used. The number bounds how many brackets go. -/
def dropArguments (names : List String) : Nat → List Token → List Token
  | n + 1, k :: x :: b :: rest =>
    let member := match x.tok with
      | .ident y => names.contains y
      | _ => false
    if member && [.ident "comptime", .sym "."].contains k.tok && b.tok == .sym "[" then
      k :: x :: dropArguments names n (splitBracket 0 rest).2
    else k :: dropArguments names n (x :: b :: rest)
  | _, toks => toks

/-- The members that `comptime` declares in the tokens `toks`, and whether each is the
same for every origin (`originMember?`). -/
def comptimeMembers : List Token → List (String × Bool)
  | ⟨.ident "comptime", _⟩ :: ⟨.ident x, line⟩ :: rest =>
    (x, (originMember? (⟨.ident x, line⟩ :: rest)).isSome) :: comptimeMembers rest
  | _ :: rest => comptimeMembers rest
  | [] => []

/-- Whether the tokens `toks` bound a type parameter by `Iterable` or `IterableOwned`, `[T: Iterable]`. -/
def boundsIterable (toks : List Token) : Bool :=
  (toks.zip (toks.drop 1)).any fun (a, b) => [.sym ":", .sym "&"].contains a.tok && [.ident "Iterable", .ident "IterableOwned"].contains b.tok

/-- The tokens `toks` of a file with each member that is the same for every origin read
without its parameters, and with the type of each that no expression asks for left open
(`openMember?`). A name that also has another declaration stays. -/
def withoutOrigins (toks : List Token) : List Token :=
  let unasked := (openMembers toks).filter fun x => !asksMember x toks
  let declared := comptimeMembers toks
  let same (x : String) := declared.all fun (y, same) => y != x || same || unasked.contains x
  let names := (declared.filter (·.2)).map (·.1) |>.filter same
  -- So is the member of a type parameter bounded by the library's trait.
  let names := if boundsIterable toks && declared.all (·.1 != "IteratorType") then "IteratorType" :: names else names
  let toks := if unasked.isEmpty then toks else leaveOpen unasked toks.length toks
  if names.isEmpty then toks else dropArguments names toks.length toks

end MojoGrimoire.Parse
