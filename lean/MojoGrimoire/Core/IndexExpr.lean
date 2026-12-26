/-!
The index in an origin that a program writes, `origin_of(xs[q.at() + 1])` (#1822).

The index is checked as an expression is, and never runs. An expression holds types, and a type holds origins, so an
index has a tree of its own. It keeps what the type of the index depends on: a text has no characters, and a number only its digits.
-/

namespace MojoGrimoire.Core

/-- An index in an origin. `span` is a slice, with its bounds, `.var ""` for one that is left out, and the keyword `|` for each after the first. The arguments of a call or of a
subscript with several, the bounds of a slice and the elements of a list or a tuple are a chain of `arg`, each with its keyword or `""`, that ends in `none`. -/
inductive IndexExpr where
  | number (digits : String)
  | text
  | truth (value : Bool)
  | var (name : String)
  | field (value : IndexExpr) (name : String)
  | element (value index : IndexExpr)
  | span (bounds : IndexExpr)
  | call (function : String) (args : IndexExpr)
  | method (value : IndexExpr) (name : String) (args : IndexExpr)
  | unary (op : String) (value : IndexExpr)
  | binary (op : String) (left right : IndexExpr)
  | choice (value test other : IndexExpr)
  | list (items : IndexExpr)
  | tuple (items : IndexExpr)
  | arg (keyword : String) (value rest : IndexExpr)
  | none
  deriving DecidableEq, Repr

/-- Whether the index `e` reads a variable, so that its value is known only when the program runs. -/
def IndexExpr.reads : IndexExpr → Bool
  | .number _ | .text | .truth _ | .none => false
  | .var x => x != ""
  | .field e _ | .span e | .call _ e | .unary _ e | .list e | .tuple e => e.reads
  | .element a b | .method a _ b | .binary _ a b | .arg _ a b => a.reads || b.reads
  | .choice a t b => a.reads || t.reads || b.reads

/-- The words of the index `e`, each part before the parts that it has. -/
def IndexExpr.words : IndexExpr → List String
  | .number n => ["n" ++ n]
  | .text => ["t"]
  | .truth b => [if b then "b1" else "b0"]
  | .var x => ["v" ++ x]
  | .field e f => ("f" ++ f) :: e.words
  | .element e i => "e" :: (e.words ++ i.words)
  | .span es => "s" :: es.words
  | .call f es => ("c" ++ f) :: es.words
  | .method e m es => ("m" ++ m) :: (e.words ++ es.words)
  | .unary op e => ("u" ++ op) :: e.words
  | .binary op a b => ("o" ++ op) :: (a.words ++ b.words)
  | .choice a t b => "i" :: (a.words ++ t.words ++ b.words)
  | .list es => "l" :: es.words
  | .tuple es => "p" :: es.words
  | .arg k e rest => ("a" ++ k) :: (e.words ++ rest.words)
  | .none => ["z"]

/-- The index whose words (`IndexExpr.words`) the list `ws` starts with, and what follows them. No index has more
than `fuel` words. -/
def IndexExpr.ofWords : Nat → List String → Option (IndexExpr × List String)
  | 0, _ | _, [] => .none
  | fuel + 1, w :: ws => do
    let name := (w.drop 1).toString
    let one := ofWords fuel
    match w.toList.head? with
    | some 'n' => return (.number name, ws)
    | some 't' => return (.text, ws)
    | some 'b' => return (.truth (w == "b1"), ws)
    | some 'v' => return (.var name, ws)
    | some 'z' => return (.none, ws)
    | some 'f' => do let (e, ws) ← one ws; return (.field e name, ws)
    | some 'e' => do let (e, ws) ← one ws; let (i, ws) ← one ws; return (.element e i, ws)
    | some 's' => do let (es, ws) ← one ws; return (.span es, ws)
    | some 'c' => do let (es, ws) ← one ws; return (.call name es, ws)
    | some 'm' => do let (e, ws) ← one ws; let (es, ws) ← one ws; return (.method e name es, ws)
    | some 'u' => do let (e, ws) ← one ws; return (.unary name e, ws)
    | some 'o' => do let (a, ws) ← one ws; let (b, ws) ← one ws; return (.binary name a b, ws)
    | some 'i' => do let (a, ws) ← one ws; let (t, ws) ← one ws; let (b, ws) ← one ws; return (.choice a t b, ws)
    | some 'l' => do let (es, ws) ← one ws; return (.list es, ws)
    | some 'p' => do let (es, ws) ← one ws; return (.tuple es, ws)
    | some 'a' => do let (e, ws) ← one ws; let (rest, ws) ← one ws; return (.arg name e rest, ws)
    | _ => .none

/-- The index `e` as Mojo writes it, with `""` for a text. -/
def IndexExpr.show : IndexExpr → String
  | .number n => n
  | .text => "\"\""
  | .truth b => if b then "True" else "False"
  | .var x => x
  | .field e f => e.show ++ "." ++ f
  | .element e i => e.show ++ "[" ++ i.show ++ "]"
  | .span es => es.show
  | .call f es => f ++ "(" ++ es.show ++ ")"
  | .method e m es => e.show ++ "." ++ m ++ "(" ++ es.show ++ ")"
  | .unary op e => "(" ++ op ++ " " ++ e.show ++ ")"
  | .binary op a b => "(" ++ a.show ++ " " ++ op ++ " " ++ b.show ++ ")"
  | .choice a t b => "(" ++ a.show ++ " if " ++ t.show ++ " else " ++ b.show ++ ")"
  | .list es => "[" ++ es.show ++ "]"
  | .tuple es => "(" ++ es.show ++ (match es with | .arg _ _ .none => ",)" | _ => ")")
  | .arg k e rest =>
    let more := match rest with | .none => "" | .arg "|" .. => ":" ++ rest.show | _ => ", " ++ rest.show
    (if k == "" || k == "|" then "" else k ++ "=") ++ e.show ++ more
  | .none => ""

/-- The functions of the library that an index in an origin may call, beside the types of numbers. -/
def indexFunctions : List String := ["len", "abs", "min", "max", "String", "Bool"]

end MojoGrimoire.Core
