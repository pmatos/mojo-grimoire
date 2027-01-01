import MojoGrimoire.Check.NumberCalls
import MojoGrimoire.Core.LibraryExtension
import MojoGrimoire.Parse.Extensions

/-!
The members of the extensions of a type of the library, as declarations of the file (#2503).

A method becomes a function whose first parameters in brackets are those of the type,
`Self` becomes the type with these, and `Self.T` the parameter `T` (`libraryParams`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The type of the library that the extension `e` extends, by its own name. -/
def FoundExtension.libraryTarget? (e : FoundExtension) : Option Name :=
  match e.target with
  | .ok (some (.prelude x)) | .ok (some (.library x)) => if (libraryParams.lookup x).isSome then some x else none
  | _ => none

/-- The name of the parameter `x` of the type in the joined program. -/
def typeParamName (mark : String) (x : Name) : Name := x ++ mark ++ "p"

/-- The tokens that the text `s` of a bound, or of several with `&`, or of a type here has. -/
def boundTokens (mark : String) (own : List Name) (s : String) : List Tok := match s with
  | "Origin[mut=mut]" => [.ident "Origin", .sym "[", .ident "mut", .sym "=", .ident (typeParamName mark "mut"), .sym "]"]
  | s => ((s.splitOn " & ").map fun s => Tok.ident (if own.contains s then typeParamName mark s else s)).intersperse (.sym "&")

/-- The parameters `ps` of a type as a function declares them, and the type applied to them. -/
def libraryHead (mark : String) (target : Name) (ps : List (Name × String)) : List Tok × List Tok :=
  let bare (x : Name) : List Tok × Name := match x.dropPrefix? "*" with
    | some y => ([.sym "*"], y.toString)
    | none => ([], x)
  let own := ps.map fun (x, _) => (bare x).2
  let declared := ps.map fun (x, bound) =>
    let (star, x) := bare x
    star ++ [Tok.ident (typeParamName mark x), .sym ":"] ++ boundTokens mark own bound
  let applied := (ps.filter (·.1 != "mut")).map fun (x, _) =>
    let (star, x) := bare x
    (if onlyInferred.contains target then [Tok.ident x, .sym "="] else star) ++ [Tok.ident (typeParamName mark x)]
  let inBrackets (parts : List (List Tok)) := (parts.intersperse [.sym ","]).flatten
  (inBrackets declared, if isLiteralTarget target then applied.flatten else
    .ident target :: if applied.isEmpty then [] else [.sym "["] ++ inBrackets applied ++ [.sym "]"])

/-- The types of the library whose own `where` asks something of the keys that no extension of them can prove. -/
def asksOfKeys : List Name := ["Dict", "Set", "Counter"]

/-- The tokens `ts` of a member with `type` for `Self`, and for `Self.x` the parameter `x` of the type if it is one of
`params`. In one of `asksOfKeys` the call `Self(…)` lacks the evidence, and the type written out does not. -/
def forLibrary (mark : String) (params : List Name) (type : List Tok) : List Token → List Token
  | ⟨.ident "Self", l⟩ :: ⟨.sym ".", d⟩ :: ⟨.ident x, k⟩ :: rest =>
    if params.contains x then ⟨.ident (typeParamName mark x), l⟩ :: forLibrary mark params type rest
    else type.map (⟨·, l⟩) ++ ⟨.sym ".", d⟩ :: ⟨.ident x, k⟩ :: forLibrary mark params type rest
  | ⟨.ident "Self", l⟩ :: ⟨.sym "(", k⟩ :: rest =>
    let made := match type with
      | .ident g :: _ => if asksOfKeys.contains g then [Tok.ident (Check.unprovenMark ++ "__init__")] else type
      | _ => type
    made.map (⟨·, l⟩) ++ ⟨.sym "(", k⟩ :: forLibrary mark params type rest
  | t :: rest => (if t.tok == .ident "Self" then type.map (⟨·, t.line⟩) else [t]) ++ forLibrary mark params type rest
  | [] => []

/-- The first parameter `p` of a method as that of a function, where `type` is what `self` holds. -/
def receiverParam (type : List Tok) (p : List Token) : List Token :=
  let line := (p.head?.map (·.line)).getD 0
  let p := if p.head?.any (·.tok == .ident "deinit") then ⟨.ident "var", line⟩ :: p.drop 1 else p
  if p.any (·.tok == .sym ":") then p else p ++ (Tok.sym ":" :: type).map (⟨·, line⟩)

/-- The member `m` of the extension `e` of the type `target` of the library, whose tokens are those of a declaration
of the file, after its extension's number. -/
def libraryMember (e : FoundExtension) (target : Name) (m : List Token) : Walk (List Token) := do
  let mark := (← get).mark
  let ps := (libraryParams.lookup target).getD []
  let names := libraryParamNames target
  let (declared, type) := libraryHead mark target ps
  -- The type of `self` names the target, which the file then imports.
  if let .ok (some (.library x)) := e.target then modify fun s => { s with library := x :: s.library }
  let own ← e.block
  let block := { own with names := own.names ++ names.map fun x => (x, LocalBinding.own (typeParamName mark x)) }
  let (ts, _) ← renameLines none [block] m
  let ts := forLibrary mark names type (splitSelf ts)
  let body := afterDecorators ts.length ts
  let line := (body.head?.map (·.line)).getD 0
  let at_ (ts : List Tok) : List Token := ts.map (⟨·, line⟩)
  let some (x, method) := memberKind m | return []
  let name : Token := ⟨.ident (if method then libraryMemberName mark target x else libraryConstantName mark target x e.number), line⟩
  let ofType := !declared.isEmpty && body.any fun t => match t.tok with
    | .ident x => names.any (typeParamName mark · == x)
    | _ => false
  if !method then
    -- A constant that names a parameter of the type has it as one of its own.
    if !ofType then return body.take 1 ++ name :: body.drop 2 else
    let rest := body.drop 2
    let isOpen := rest.head?.any (·.tok == .sym "[")
    return body.take 1 ++ name :: at_ [.sym "["] ++ at_ declared ++ at_ [.sym ",", .sym "//"] ++
      (if isOpen then at_ [.sym ","] ++ rest.drop 1 else at_ [.sym "]"] ++ rest)
  let decorators := splitDecorators (ts.take (ts.length - body.length))
  let kept := decorators.filter (!·.any (·.tok == .ident "staticmethod"))
  let isStatic := kept.length != decorators.length || takesNoReceiver own? none m
  let rest := body.drop 2
  let (brackets, rest) := if rest.head?.any (·.tok == .sym "[") then
      let (group, after) := splitGroup (rest.drop 1)
      (group, after.drop 1)
    else ([], rest)
  let more := splitParts (.sym ",") brackets.length brackets
  let more : List Token := (more.intersperse (at_ [.sym ","])).flatten
  let several := ps.any (·.1.startsWith "*")
  let (params, after) := splitGroup (rest.drop 1)
  -- Nothing holds the origin of a view where neither the parameters nor the body name it.
  let isOther := isStatic || ((splitParts (.sym ",") params.length params).head?).any (·.any (·.tok == .sym ":"))
  let isNamed (x : Name) := body.any (·.tok == .ident (typeParamName mark x))
  let declared := if !isOther || !ps.any (·.1 == "origin") then declared else
    (libraryHead mark target (ps.filter fun (x, _) => isNamed x || x == "mut" && isNamed "origin")).1
  let brackets := if declared.isEmpty then more else at_ declared ++
    (if several then [] else at_ [.sym ",", .sym "//"]) ++ (if more.isEmpty then [] else at_ [.sym ","] ++ more)
  let params := match splitParts (.sym ",") params.length params with
    | p :: ps => if isStatic then params else ((receiverParam type p :: ps).intersperse (at_ [.sym ","])).flatten
    | [] => params
  let whole := kept.flatten ++ body.take 1 ++ [name] ++
    (if brackets.isEmpty then [] else at_ [.sym "["] ++ brackets ++ at_ [.sym "]"]) ++ rest.take 1 ++ params ++ after
  -- Only an initializer may call what it makes `self`.
  let whole := if x != "__init__" then whole else whole.map fun t =>
    if t.tok == .ident "self" then { t with tok := .ident ("self" ++ mark ++ "o") } else t
  return hiddenDecorator line extensionDecorator ([.int e.number] ++ if isStatic && x != "__init__" then [.int 1] else []) ++ whole
where
  /-- Whether `x` names the type: the names of the types of numbers are those of `SIMD` too. -/
  own? (x : Name) : Bool := x == e.written || target == "SIMD" && (NumTy.ofPrelude? x).isSome
  /-- The lines of the decorators `ts`. -/
  splitDecorators (ts : List Token) : List (List Token) :=
    (splitParts .newline ts.length ts).filterMap fun p =>
      if p.isEmpty then none else some (p ++ [⟨.newline, (p.head?.map (·.line)).getD 0⟩])

/-- The declarations of the file that the extension `e` of a type of the library makes. -/
def libraryItems (e : FoundExtension) : Walk (List (List Token)) := do
  let some target := e.libraryTarget? | return []
  (takenMembers e).mapM (libraryMember e target)

end MojoGrimoire.Parse
