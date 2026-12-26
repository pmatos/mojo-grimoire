import MojoGrimoire.Check.HashCalls
import MojoGrimoire.Parse.BuildSource
import MojoGrimoire.Parse.CallNames
import MojoGrimoire.Parse.Hashing
import MojoGrimoire.Parse.InputSource

/-!
What a program with a hasher of its own has of the library (#2056), as declarations in
the language itself: the trait `Hasher`, whose three methods a hasher must have, and the
function `hash` with the type of the hasher in brackets.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The trait `Hasher`. -/
def hasherTraitSource : String := "
trait Hasher:
    def _update_with_simd(mut self, value: SIMD[_, _]): ...

    def update(mut self, bytes: ImmSpan[Byte, _]): ...

    def finish(self) -> UInt64: ...
"

/-- The function `hash` for the hasher of the type that a call gives in brackets, under
a name of its own (`hashWithName`). -/
def hashWithSource : String := "
def _hash_with[T: Hashable, //, HasherType: Defaultable & Hasher & Deinitable](hashable: T) -> UInt64:
    var hasher = HasherType()
    hashable.__hash__(hasher)
    return hasher.finish()
"

/-- The name of the function of `hashWithSource`, which a program can write but has no
reason to: one that declares it itself has no `hash` with brackets. -/
def hashWithName : Name := "_hash_with"

/-- Whether the program `prog` declares a hasher, or asks for one with a parameter in
brackets that has another trait too. A parameter that is only a `Hasher` takes any
(`anyHasherName`) and needs no declaration. -/
def declaresHasher (prog : Program) : Bool :=
  prog.structs.any (·.conformances.contains "Hasher") ||
    prog.generics.any (·.2.any (·.2.contains "Hasher")) ||
    prog.signatures.any (·.2.params.any (·.bounds.contains "Hasher"))

/-- Whether the tokens `toks` name the trait `Hasher` where it is no bound of a parameter
in brackets and no import: as the type of an argument, as a value, or in a question. -/
def namesHasher (toks : List Token) : Bool :=
  let step (acc : Nat × Bool × Bool) (t : Token) : Nat × Bool × Bool :=
    let (depth, imports, found) := acc
    match t.tok with
    | .sym "[" => (depth + 1, imports, found)
    | .sym "]" => (depth - 1, imports, found)
    | .ident "import" => (depth, true, found)
    | .newline => (depth, false, found)
    | .ident "Hasher" => (depth, imports, found || (depth == 0 && !imports))
    | _ => acc
  (toks.foldl step (0, false, false)).2.2

/-- The expression `e` as a call of `hashWithName` if it is `hash[H](x)`, or as one of the
names of `hash` (`hashNames`) if `H` is `DefaultHasher`. -/
def hashWithCall (e : Expr) : Expr :=
  let call (brackets : String) (args : List Expr) : Expr :=
    let f := "hash" ++ brackets
    .call (if hashNames.contains f then f else hashWithName ++ brackets) args
  match e with
  | .call f args => if f.startsWith "hash[" then call (f.drop 4).toString args else e
  | .callValue _ (.place (.index (.var "hash") i)) args =>
    call ("[" ++ ", ".intercalate (((indices? i).getD [i]).map typeArgText) ++ "]") args
  | e => e

/-- The program `prog`, parsed from the tokens `toks`, with the trait `Hasher` after its
own declarations if it imports it and declares a hasher or names the trait, and with the function `hash`
in brackets if it calls it so. -/
def withHasher (toks : List Token) (prog : Program) : Program :=
  let own := prog.structs.map (·.name) ++ prog.funs.map (·.name) ++ prog.constants.map (·.name)
  let ts := toks.map (·.tok)
  let calls := !own.contains "hash" && !own.contains hashWithName &&
    (ts.zip (ts.drop 1)).any fun (t, u) => t == .ident "hash" && u == .sym "["
  let prog := if calls then mapConstants (mapFuns prog (FunDecl.mapIn id hashWithCall)) hashWithCall else prog
  let with_ (source : String) (prog : Program) : Program :=
    match parseRaw source with
    | .error _ => prog
    | .ok lib => withDeclarations prog lib
  let calls := calls && prog.funs.any fun fd => (Stmt.blockCallNames fd.body).any (·.startsWith hashWithName)
  let named := (declaresHasher prog || namesHasher toks) && (importsOf toks).contains "Hasher"
  let prog := if (calls || named) && !own.contains "Hasher" then with_ hasherTraitSource prog else prog
  if calls then with_ hashWithSource prog else prog

end MojoGrimoire.Parse
