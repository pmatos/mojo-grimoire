import MojoGrimoire.Core.LibraryExtension
import MojoGrimoire.Parse.ModuleMembers

/-!
The tokens of a method of an extension, and what they become among the methods of a struct (#2503).

The language checks such a method as a free function, so its first parameter may have any type, or be missing. The
struct has one of these as a static method.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What a member of an extension declares: its name, and whether it is a method. -/
def memberKind (ts : List Token) : Option (Name × Bool) :=
  match (afterDecorators ts.length ts).map (·.tok) with
  | Tok.ident "def" :: .ident x :: _ => some (x, true)
  | Tok.ident "comptime" :: .ident x :: _ => some (x, false)
  | _ => none

/-- The names of the parameters in the list `ts`, each with whether it is one in brackets that a
name declares. -/
def bracketNames (ts : List Token) : List Name :=
  (splitParts (.sym ",") ts.length ts).filterMap fun p =>
    (patternNames (p.takeWhile fun t => t.tok != .sym ":" && t.tok != .sym "=")).getLast?

/-- The names that stand in the list of the tokens `ts`. -/
def listedNames (ts : List Token) : List Name := ts.filterMap fun t => match t.tok with
  | .ident x => some x
  | _ => none

/-- Whether the function whose tokens are `ts`, a method of an extension without `@staticmethod`,
takes no value of the struct first: it has no parameter, or its first one has the type of something
else than `Self` or the struct, which `own` names, and which has the parameters `params`, if it matters
what stands for them. -/
def takesNoReceiver (own : Name → Bool) (params : Option (List Name)) (ts : List Token) : Bool := Id.run do
  let mut rest := (afterDecorators ts.length ts).drop 2
  if rest.head?.any (·.tok == .sym "[") then rest := (splitGroup (rest.drop 1)).2.drop 1
  let list := (splitGroup (rest.drop 1)).1
  let some first := (splitParts (.sym ",") list.length list).find? fun p =>
    !(p.length == 1 && p.all fun t => t.tok == .sym "*" || t.tok == .sym "/") | return true
  if first.isEmpty || first.head?.any (·.tok == .sym "*") then return true
  match (splitOutside (· == .sym ":") 0 [] first).2 with
  | _ :: ⟨.ident t, _⟩ :: ⟨.sym "[", _⟩ :: after =>
    let given := listedNames (splitGroup after).1
    return !(own t && params.all (given.filter (· != "Self") == ·))
  | _ :: ⟨.ident t, _⟩ :: _ => return !(t == "Self" || own t)
  | [] => return false
  | _ => return true

/-- The tokens `ts` with each name `Self.x`, or that of another owner than `Self`, in its three parts. -/
def splitSelf (ts : List Token) : List Token := ts.flatMap fun t => match t.tok with
  | .ident x => match x.splitOn "." with
    | [owner, m] => if owner.isEmpty || m.isEmpty then [t] else [⟨.ident owner, t.line⟩, ⟨.sym ".", t.line⟩, ⟨.ident m, t.line⟩]
    | _ => [t]
  | _ => [t]

/-- The line of a decorator that no program can write, with the arguments `args`, before a
declaration on the line `line`. -/
def hiddenDecorator (line : Nat) (name : Name) (args : List Tok) : List Token :=
  let words : List Tok := [.sym "@", .ident name, .sym "("] ++ args.intersperse (.sym ",") ++ [.sym ")", .newline]
  words.map (⟨·, line⟩)

/-- The method `m` of an extension where an initializer that copies or moves a value takes one argument
more, which no program can write and which has a default value: such an initializer is not the one that a
copy or a move runs, and where the struct has one of those a call that names `copy` or `move` cannot
choose. -/
def besideCopies (m : List Token) : List Token :=
  let (before, own) := splitOutside (· == .ident "def") 0 [] m
  match own with
  | d :: ⟨.ident "__init__", k⟩ :: ⟨.sym "(", l⟩ :: rest =>
    let (group, after) := splitGroup rest
    let names := (splitParts (.sym ",") group.length group).map fun p => (patternNames (p.takeWhile (·.tok != .sym ":"))).getLast?
    if ![[some "self", none, some "copy"], [some "self", none, some "move"]].contains names then m else
    before ++ [d, ⟨.ident "__init__", k⟩, ⟨.sym "(", l⟩] ++ group ++
      [Tok.sym ",", .ident "$extension", .sym ":", .ident "Int", .sym "=", .int 0].map (⟨·, l⟩) ++ after
  | _ => m

/-- The method `ts` without those of its parameters in brackets that have the name of one of the parameters `params` of
the struct: such a name stands for what the struct has, and no call gives it. -/
def withoutOuterParams (params : List Name) (ts : List Token) : List Token :=
  let (before, own) := splitOutside (· == .ident "def") 0 [] ts
  match own with
  | d :: x :: ⟨.sym "[", l⟩ :: rest =>
    if x.tok != .ident "__init__" then ts else
    let (group, after) := splitGroup rest
    let kept := (splitParts (.sym ",") group.length group).filter fun p => !(bracketNames p).any params.contains
    let kept := (kept.intersperse [⟨.sym ",", l⟩]).flatten
    if kept.length == group.length then ts else
    before ++ [d, x] ++ if kept.isEmpty then after.drop 1 else ⟨.sym "[", l⟩ :: kept ++ after
  | _ => ts

/-- The tokens after the `(` of the parameters of the method `ts`, with those before them. -/
def atParams (ts : List Token) : List Token × List Token :=
  let body := afterDecorators ts.length ts
  let brackets := if (body.drop 2).head?.any (·.tok == .sym "[") then (splitGroup (body.drop 3)).1.length + 2 else 0
  ts.splitAt (ts.length - body.length + brackets + 3)

/-- Whether the first parameter of the method `ts` has the convention `word`. -/
def firstIs (word : Name) (ts : List Token) : Bool :=
  match (atParams ts).2.map (·.tok) with
  | Tok.ident x :: Tok.ident _ :: _ => x == word
  | _ => false

/-- The method `ts`, whose first parameter is `out`, with the type `t` for that when it has none. -/
def typedOut (t : Name) (ts : List Token) : List Token :=
  let (before, after) := atParams ts
  match after with
  | o :: x :: rest => if rest.head?.any (·.tok == .sym ":") then ts else before ++ [o, x, ⟨.sym ":", x.line⟩, ⟨.ident t, x.line⟩] ++ rest
  | _ => ts

/-- The method `ts` under the name `x`. -/
def named (x : Name) (ts : List Token) : List Token :=
  let body := afterDecorators ts.length ts
  ts.take (ts.length - body.length) ++ body.take 1 ++ ((body.drop 1).take 1).map ({ · with tok := .ident x }) ++ body.drop 2

end MojoGrimoire.Parse
