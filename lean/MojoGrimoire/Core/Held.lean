import MojoGrimoire.Core.Types

/-!
The type of a struct with origin parameters (#1822).

`struct V[o: Origin]` holds a pointer or a view whose origin is `Self.o`, and
each value of it has a type that names its origins, `V[origin_of(a)]`. The
type is the struct's name with one origin for each parameter after it, in
the order of the declaration, and what the pointers with that origin may do.
A source identifier cannot contain `$`, so no struct has such a name.
-/

namespace MojoGrimoire.Core

/-- What a struct's type says of one of its origin parameters: the origin,
and what a pointer with it may do. -/
abbrev HeldOrigin := PointerKind × PointerOrigin

/-- What starts the origins in the name of a struct's type. -/
def heldMark : String := "${"

/-- The characters that part the text of an origin, each with what stands for
it in a name. -/
def heldEscapes : List (Char × String) :=
  [('%', "%0"), ('{', "%1"), ('}', "%2"), (';', "%3"), ('&', "%4"), ('/', "%5"), ('|', "%6"), (',', "%7"), ('.', "%8"), ('[', "%9")]

/-- The name `x` with no character that parts the text of an origin. -/
def escapeHeld (x : String) : String :=
  String.join (x.toList.map fun c => (heldEscapes.lookup c).getD (String.singleton c))

/-- The name that `escapeHeld` gives the text `x` for. -/
def unescapeHeld (x : String) : String :=
  let rec go : List Char → List Char
    | '%' :: d :: cs => ((heldEscapes.find? (·.2 == String.ofList ['%', d])).elim '%' (·.1)) :: go cs
    | c :: cs => c :: go cs
    | [] => []
  String.ofList (go x.toList)

/-- The text of a part of an index in a type's name. -/
def heldIndex : IndexPart → String
  | .value path => "v" ++ ",".intercalate (path.map escapeHeld)
  | .element path => "e" ++ ",".intercalate (path.map escapeHeld)
  | .result f => "r" ++ escapeHeld f
  | .mention path => "m" ++ ",".intercalate (path.map escapeHeld)

/-- The part of an index that `heldIndex` gives the text `x` for. -/
def heldIndex? (x : String) : Option IndexPart :=
  let rest := (x.drop 1).toString
  let path := (rest.splitOn ",").map unescapeHeld
  if x.startsWith "v" then some (.value path) else if x.startsWith "e" then some (.element path)
  else if x.startsWith "r" then some (.result (unescapeHeld rest))
  else if x.startsWith "m" then some (.mention path) else none

/-- The text of a step of an origin in a type's name. -/
def heldStep : OriginStep → String
  | .field f => "f" ++ escapeHeld f
  | .element => "e"
  | .index => "i"
  | .indexBy parts => "b" ++ ":".intercalate (parts.map heldIndex)
  | .pointee => "p"
  | .origin => "o"
  | .mut can => if can then "m" else "r"

/-- The step that `heldStep` gives the text `x` for. -/
def heldStep? (x : String) : Option OriginStep :=
  match x with
  | "e" => some .element
  | "i" => some .index
  | "p" => some .pointee
  | "o" => some .origin
  | "m" => some (.mut true)
  | "r" => some (.mut false)
  | x =>
    let rest := (x.drop 1).toString
    if x.startsWith "f" then some (.field (unescapeHeld rest))
    else if x.startsWith "b" then ((rest.splitOn ":").mapM heldIndex?).map .indexBy else none

/-- The text of a place of an origin in a type's name. -/
def heldPart (p : OriginPart) : String := "/".intercalate (escapeHeld p.root :: p.steps.map heldStep)

/-- The text of one origin in a type's name. -/
def heldText : HeldOrigin → String
  | (k, o) =>
    (match k with
      | .changing => "c"
      | .reading => "r"
      | .inferred => "i"
      | .same xs => "s" ++ ",".intercalate (xs.map escapeHeld)) ++ "|" ++
    match o with
      | .open => "_"
      | .untracked => "u"
      | .any => "a"
      | .static => "t"
      | .parts ps => "p" ++ "&".intercalate (ps.map heldPart)

/-- The place that `heldPart` gives the text `x` for. -/
def heldPart? (x : String) : Option OriginPart :=
  match x.splitOn "/" with
  | x :: steps => (steps.mapM heldStep?).map (⟨unescapeHeld x, ·⟩)
  | [] => none

/-- The origin that `heldText` gives the text `x` for. -/
def heldText? (x : String) : Option HeldOrigin := do
  let [k, o] := x.splitOn "|" | none
  let kind ← match k with
    | "c" => some .changing
    | "r" => some .reading
    | "i" => some .inferred
    | k => if k.startsWith "s" then some (.same (((k.drop 1).toString.splitOn ",").map unescapeHeld)) else none
  let origin ← match o with
    | "_" => some .open
    | "u" => some .untracked
    | "a" => some .any
    | "t" => some .static
    | "p" => some (.parts [])
    | o => if !o.startsWith "p" then none else
      ((o.drop 1).toString.splitOn "&").mapM heldPart? |>.map .parts
  return (kind, origin)

/-- The name of the type of a value of the struct `s` whose origin parameters
are `os`. -/
def heldName (s : Name) (os : List HeldOrigin) : Name :=
  if os.isEmpty then s else s ++ heldMark ++ ";".intercalate (os.map heldText) ++ "}"

/-- The struct that a type's name names, and its origins (`heldName`). -/
def heldParts (s : Name) : Name × List HeldOrigin :=
  if !s.endsWith "}" then (s, []) else
  match s.splitOn heldMark with
  | [b, os] => (((os.dropEnd 1).toString.splitOn ";").mapM heldText?).elim (s, []) (b, ·)
  | _ => (s, [])

/-- The struct that a type's name names. -/
def heldStruct (s : Name) : Name := if s.endsWith "}" then (heldParts s).1 else s

/-- The struct that a call of a method names with the type's name `s`: with its origins, `V[origin_of(a)].m(x)`,
unless they all are left to the arguments, as in `V[_].m(x)` and `V.m(x)`. -/
def namedReceiver (s : Name) : Name :=
  match heldParts s with
  | (b, os) => if os.all (·.2 == .open) then b else s

/-- Whether `t` is the type of a value of the struct `s`, whatever its
origins. -/
def isOwn (s : Name) : Ty → Bool
  | .struct u => u == s || heldStruct u == s
  | _ => false

end MojoGrimoire.Core
