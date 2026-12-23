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

/-- The tokens `toks` of a file with each member that is the same for every origin read
without its parameters. A name that also has another declaration stays. -/
def withoutOrigins (toks : List Token) : List Token :=
  let declared := comptimeMembers toks
  let names := (declared.filter (·.2)).map (·.1) |>.filter fun x => declared.all fun (y, same) => y != x || same
  if names.isEmpty then toks else dropArguments names toks.length toks

end MojoGrimoire.Parse
