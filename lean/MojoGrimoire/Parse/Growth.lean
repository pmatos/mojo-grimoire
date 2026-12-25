import MojoGrimoire.Core.Quick.Lookup
import MojoGrimoire.Parse.Infer
import Std.Data.HashSet

/-!
The new declarations of a program that grows.

Compile-time code adds one declaration after another: a function for a new
value, a struct for new parameters of a generic one, a method that something
calls. What inference makes of the others stays as it is, so only the new
declarations are made ready for inference, among those that they name
(`MojoGrimoire.Parse.Ready.grown`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The function `fd` with no body: inference of others needs only its
signature. -/
def bareFun (fd : FunDecl) : FunDecl := { fd with body := [.pass] }

/-- The struct `sd` with no bodies. -/
def bareStruct (sd : StructDecl) : StructDecl :=
  { sd with init := sd.init.map bareFun, methods := sd.methods.map bareFun
            replacedInits := sd.replacedInits.map bareFun, deinit := sd.deinit.map fun _ => [.pass] }

/-- The program `prog` with no body: inference needs only the types of the
declarations. -/
def bodiless (prog : Program) : Program :=
  { prog with funs := prog.funs.map bareFun, structs := prog.structs.map bareStruct, order := [] }

/-- Whether two functions have one signature, known at once when they are one
object. -/
def sameSignature (a b : FunDecl) : Bool :=
  withPtrEq a b (fun _ => decide (bareFun a = bareFun b)) (by rintro rfl; simp)

/-- Whether two structs differ in no more than bodies, known at once when they
are one object. -/
def sameShape (a b : StructDecl) : Bool :=
  withPtrEq a b (fun _ => decide (bareStruct a = bareStruct b)) (by rintro rfl; simp)

/-- For each of the declarations `news`, whether it differs from the one that
stood at its place in `olds`; nothing if there are fewer than before. -/
def freshOnes {α : Type} (same : α → α → Bool) : List α → List α → Option (List Bool)
  | [], news => some (news.map fun _ => true)
  | _ :: _, [] => none
  | a :: olds, b :: news => (freshOnes same olds news).map fun rest => (!same a b) :: rest

/-- The names in the type `t`, those inside a name with brackets too. -/
def namesInType (t : Ty) : List Name :=
  (Ty.structNames t).flatMap fun s =>
    if s.contains '[' then s :: (s.splitToList fun c => "[](), =:*".contains c) else [s]

/-- The names in the signature of the function `fd`. -/
def namesInSignature (fd : FunDecl) : List Name :=
  fd.params.flatMap (namesInType ·.ty) ++ namesInType fd.result

/-- The names in the fields and in the traits of the struct `sd`, and with
`whole`, or in a trait or a type of the library, those in its signatures. -/
def namesInStruct (sd : StructDecl) (whole : Bool) : List Name :=
  sd.conformances ++ sd.fields.flatMap (namesInType ·.2) ++
    if whole || sd.trait || isAppliedName sd.name then
      (sd.init.toList ++ sd.replacedInits ++ sd.methods).flatMap namesInSignature else []

/-- The names `names` and those that the structs `sds` of these names name in
their fields and traits, and so on, up to `fuel` times. -/
def namesReached (sds : List StructDecl) : Nat → Std.HashSet Name → List Name → Std.HashSet Name
  | 0, seen, _ => seen
  | fuel + 1, seen, names =>
    let new := names.filter (!seen.contains ·)
    if new.isEmpty then seen else
    let seen' := seen.insertMany new
    let more := (sds.filter fun sd => seen'.contains sd.name && !seen.contains sd.name).flatMap
      (namesInStruct · false)
    namesReached sds fuel seen' more

/-- The part that a declaration has in a program that grows: it is made ready
now, it is only there for others to name, or it is left out. -/
inductive Part
  | fresh
  | named
  | left
  deriving BEq

/-- The declarations at the places `parts`: the fresh ones from `news`, which
holds those that are named too, and the others from `olds`. -/
def placed {α : Type} : List Part → List α → List α → List α
  | .fresh :: ps, olds, n :: news => n :: placed ps olds.tail news
  | .named :: ps, o :: olds, _ :: news => o :: placed ps olds news
  | .left :: ps, o :: olds, news => o :: placed ps olds news
  | _, _, _ => []

/-- What a program that grows makes ready: the part of each struct and of each
function, the small program that holds the fresh ones and those that they
name, and the structs of the library that they name. -/
structure Growth where
  structs : List Part
  funs : List Part
  small : Program
  library : List StructDecl

/-- The growth of the program `prog`, of which the declarations at `structs`
and `funs` are fresh, beside the structs `library`. A function whose name a
fresh one has too is fresh, as the two are overloads now. -/
def Growth.of (prog : Program) (structs funs : List Bool) (library : List StructDecl := []) : Growth :=
  let again := ((prog.funs.zip funs).filter (·.2)).map (·.1.name)
  let funs := (prog.funs.zip funs).map fun (fd, new) => if new || again.contains fd.name then Part.fresh else .left
  let names := ((prog.structs.zip structs).filter (·.2)).flatMap (namesInStruct ·.1 true) ++
    ((prog.funs.zip funs).filter (·.2 == .fresh)).flatMap (namesInSignature ·.1)
  let all := prog.structs ++ library
  let seen := namesReached all (all.length + 1) ∅ names
  let structs := (prog.structs.zip structs).map fun (sd, new) =>
    if new then Part.fresh else if seen.contains sd.name then .named else .left
  let funs := (prog.funs.zip funs).map fun (fd, p) => if p == .left && seen.contains fd.name then Part.named else p
  let small := { prog with
    structs := ((prog.structs.zip structs).filter (·.2 != .left)).map (·.1)
    funs := ((prog.funs.zip funs).filter (·.2 != .left)).map (·.1) }
  -- The types of the library that the small program names need not be declared again.
  let types := if library.isEmpty then [] else programTuples (namesTuples small)
  let seen := if types.isEmpty then seen else namesReached all (all.length + 1) seen (hasherName :: anyHasherName :: types)
  { structs, funs, small, library := library.filter (seen.contains ·.name) }

/-- The program `old`, of which `g` speaks of the first `n` structs and `k`
functions, grown by `g`, where `new` is what became of `g.small`. Each may have declarations of the library after those of the program: those of
`old` come first, then what `new` has beside them. -/
def Growth.join (g : Growth) (n k : Nat) (old new : Program) : Program :=
  let join {α : Type} (name : α → Name) (parts : List Part) (n : Nat) (olds news : List α) : List α :=
    let own := (parts.filter (· != .left)).length
    let library := olds.drop n
    placed parts (olds.take n) (news.take own) ++ library ++
      (news.drop own).filter fun d => !library.any (name · == name d)
  { old with
    structs := join (·.name) g.structs n old.structs new.structs
    funs := join (·.name) g.funs k old.funs new.funs }

end MojoGrimoire.Parse
