import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Core.Library

/-!
What a signature must prove of the types that it names (#2051). A type of the library asks something of its
arguments: `Dict[K, V]` that keys can be compared, hashed and moved, and that values can be moved. Where an
argument is a type parameter, its bounds, or the `where` of the function, must say so.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What stands for a type of the library whose first argument, of the types `ts`, lacks a trait without which there is
no such type: of a type parameter, a signature tells it as a claim that is not proved (`provenTypes`). -/
def unfitArgument (prog : Program) (ts : List Ty) : Ty :=
  hiddenTy (if ts.head?.any fun | .struct k => isArchetype prog k | _ => false then "$indexBound" else "$indexType")

/-- The traits that the generic type `g` of the library asks of each of its arguments, beyond those without which
its arguments are none at all (`hiddenTy "$indexBound"`). -/
def argumentNeeds : Name → List Name
  | "Dict" | "DictEntry" => ["Movable", "Movable"]
  | "Set" | "Deque" | "LinkedList" => ["Movable"]
  | "Counter" | "BinaryHeap" => ["Deinitable"]
  | _ => []

/-- The arguments in the text `s` of an applied type, `Dict[Int, List[T]]`. -/
def argumentTexts (s : Name) : List Name :=
  let inner := (((s.dropWhile (· != '[')).drop 1).dropEnd 1).toString
  let (_, last, done) := inner.toList.foldl (init := (0, "", [])) fun (depth, now, done) c =>
    if c == ',' && depth == 0 then (depth, "", now :: done) else
    (if c == '[' || c == '(' then depth + 1 else if c == ']' || c == ')' then depth - 1 else depth, now.push c, done)
  (last :: done).reverse.map (·.trimAscii.toString)

/-- The first generic type of the library in the type named `s` that asks more of a type parameter than is known of
it, looking at most `n` types deep. -/
def unprovenName? (prog : Program) : Nat → Name → Option Name
  | 0, _ => none
  | n + 1, s => do
    let g ← genericOf? s
    let args := argumentTexts s
    if ((argumentNeeds g).zip args).any fun (k, a) => isArchetype prog a && lacksBound prog (.struct a) k then some g
    else args.findSome? (unprovenName? prog n)

mutual
/-- `unprovenName?` for the type `t` of a parameter or a result. -/
def unprovenType? (prog : Program) : Ty → Option Name
  | .list t | .array t _ | .listIter t _ => unprovenType? prog t
  | .struct s => if .struct s == hiddenTy "$indexBound" then some "$indexBound" else unprovenName? prog 8 s
  | .fn ps r _ => unprovenParams? prog ps <|> unprovenType? prog r
  | _ => none

/-- `unprovenType?` for the types of the parameters `ps`. -/
def unprovenParams? (prog : Program) : FnParams → Option Name
  | .nil => none
  | .cons _ _ t ps => unprovenType? prog t <|> unprovenParams? prog ps
end

/-- Rejects a signature that names one of the types `ts` whose arguments are not known to have what it asks of them.
Every other error of the signature comes first. -/
def provenTypes (prog : Program) (ts : List Ty) : Except CheckError Unit :=
  match ts.findSome? (unprovenType? prog) with
  | some g => throw (.unprovenConstraint g)
  | none => pure ()

/-- Whether the type `t`, which is no valid one, is so only since an argument is not known to have what it needs
(`provenTypes`). -/
def onlyUnproven (prog : Program) (t : Ty) : Bool :=
  (typeError prog t matches .typeMismatch ..) && (unprovenType? prog t).isSome

end MojoGrimoire.Check
