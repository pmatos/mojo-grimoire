import MojoGrimoire.Check.Binding
import MojoGrimoire.Check.FunctionKeys
import MojoGrimoire.Check.PreludeTraits
import MojoGrimoire.Check.TextIters
import MojoGrimoire.Check.Quick.Structs
import MojoGrimoire.Check.HeldTypes
import MojoGrimoire.Core.OptOut
import MojoGrimoire.Print.Type

/-!
Generic functions and their instances (#1333).

A generic function, `def g[T: K & L](x: T)`, is checked once, against its
bounds: each of its type parameters stands for any type that meets them,
a declaration (an archetype, `StructDecl.archetype`) named
after the parameter and the function (`archetypeName`). A call runs an
instance of the function, its declaration with each archetype replaced
by a type: the call names the instance, `g[S]`, by its type arguments,
written in the call or inferred from its arguments' types
(`genericCall`). An instance exists only when its type arguments meet
the bounds; the call of any other names the error (`instanceError`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The declaration of the generic function `g`: a function of the
program, or for `S.m`, a generic method, the method `m` of the struct `S`,
whose first parameter is its receiver. -/
def genericDecl (prog : Program) (g : Name) : Option FunDecl :=
  match g.splitOn "." with
  | [s, m] => (findStruct prog s).bind fun sd => sd.methods.find? (·.name == m)
  | _ => prog.funs.find? (·.name == g)

/-- The parameters of the generic function `g` that a call's arguments
fill: all of a function's, and a method's after its receiver. -/
def genericParams (g : Name) (fd : FunDecl) : List Param :=
  if g.contains '.' then fd.params.drop 1 else fd.params

/-- The pieces of `cs` between the commas outside any brackets, each
without the space after the comma; `depth` counts the brackets open, and
`piece` holds the piece being read, reversed. -/
def splitTypeArgs (depth : Nat) (piece : List Char) : List Char → List String
  | [] => [String.ofList piece.reverse]
  | c :: cs =>
    if c == ',' && depth == 0 then String.ofList piece.reverse :: splitTypeArgs 0 [] cs
    else if c == ' ' && piece.isEmpty then splitTypeArgs depth [] cs
    else
      let depth := if c == '[' || c == '(' then depth + 1 else if c == ']' || c == ')' then depth - 1 else depth
      splitTypeArgs depth (c :: piece) cs

/-- The generic function and the type arguments that the name of an
instance (`instanceName`) holds; none for any other name. -/
def decodeInstance (f : Name) : Option (Name × List String) :=
  match f.splitOn "[" with
  | g :: rest@(_ :: _) =>
    if f.endsWith "]" then some (g, splitTypeArgs 0 [] ("[".intercalate rest).toList.dropLast)
    else none
  | _ => none

/-- The traits `ks` with those they inherit, by the traits of the
program and the prelude (`preludeParents`), `fuel` levels deep. -/
def boundNames (prog : Program) : Nat → List Name → List Name
  | 0, ks => ks
  | n + 1, ks => ks ++ ks.flatMap fun k => match findStruct prog k with
    | some sd => if sd.trait then boundNames prog n sd.conformances else []
    | none => preludeParents k

/-- Whether the traits that `sd` names, with those they inherit, hold `k`; in
the prelude `TrivialRegisterPassable` inherits what lets a value be moved,
copied and destroyed. -/
def givesBound (prog : Program) (sd : StructDecl) (k : Name) : Bool :=
  let names := boundNames prog (prog.structs.length + 1) sd.conformances
  names.contains k || names.contains "TrivialRegisterPassable" && (preludeParents "TrivialRegisterPassable").contains k

/-- Whether a value of type `t` meets the bound `k`: the name of a type as a value none, and every other type `AnyType`; a
struct or an archetype the traits it names and those they inherit, and
`Copyable` or `ImplicitlyCopyable` when its values are copied
so, and a struct also `Movable` and `Deinitable`, unless it opts out of
them (`StructDecl.optsOut`, #2051), and `RegisterPassable` with
`TrivialRegisterPassable`; a number, `Bool`, `String`, `Error` and `NoneType` the prelude's
traits they conform to, and a list or an array those that its elements give it.
What meets the traits that `KeyElement` stands for meets it (`preludeParents`). -/
def conformsTo (prog : Program) (t : Ty) (k : Name) : Bool :=
  !isTypeValueTy t && (meets t k || (k == "KeyElement" && (preludeParents k).all (meets t)))
where
  /-- Whether the declaration of `t`, or what it holds, gives it the trait `k`. -/
  meets (t : Ty) (k : Name) : Bool := k == "AnyType" || match t with
  | .num _ => intTraits.contains k
  | .bool => boolTraits.contains k
  | .string | .str _ => stringTraits.contains k
  | .struct s => match findStruct prog s with
    | some sd => !sd.trait &&
      (givesBound prog sd k || (k == "RegisterPassable" && sd.registerPassable && !sd.archetype) ||
        ((k == "Copyable" || k == "Movable") && sd.copying != .none) || (k == "ImplicitlyCopyable" && sd.copying == .implicit) ||
        (!sd.archetype && (k == "Movable" || k == "Deinitable") && !sd.optsOut k))
    | none => t == errorTy prog && errorTraits.contains k || s == "StaticString" && staticStringTraits.contains k
  | .list u =>
    ["Movable", "Sized", "Iterable", "IterableOwned", "Boolable", "Defaultable"].contains k ||
      (k == "Deinitable" && (meets u k || !(u matches .struct _ | .list _ | .array ..))) || (["Copyable", "Equatable", "Writable", "Hashable"].contains k && meets u k)
  | .array u _ =>
    ["Sized", "Iterable", "IterableOwned"].contains k || (["Movable", "Deinitable"].contains k && (meets u k || !(u matches .struct _ | .list _ | .array ..))) ||
      (["Copyable", "Equatable", "Writable", "Hashable", "Comparable", "Defaultable"].contains k && meets u k)
  | .noneType => ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable", "Defaultable",
      "RegisterPassable", "TrivialRegisterPassable"].contains k
  | .fn .. => ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "RegisterPassable",
      "TrivialRegisterPassable"].contains k
  | t@(.listIter u l) => !isTextIter t && refConforms u l (meets u k) k
  | _ => false

/-- Whether `s` names the archetype of a type parameter. -/
def isArchetype (prog : Program) (s : Name) : Bool :=
  (findStruct prog s).any (·.archetype)

/-- Whether the values of the type `t` lack the trait `k`, `Movable` or
`Deinitable`: `t` is a type parameter whose bound does not give it (#1333), the
type of `self` in a trait that does not inherit it, a struct that opts out of it, or a type that holds one of these (#2051).
`Movable` comes with `Copyable` and `ImplicitlyCopyable` too, as they inherit
it, and `Deinitable` only with itself or a trait that inherits it. -/
def lacksBound (prog : Program) (t : Ty) (k : Name) : Bool := match t with
  | .struct s => match findStruct prog s with
    | some sd =>
      let given := if sd.trait then givesBound prog sd k else !(sd.archetype || sd.optsOut k) || conformsTo prog t k
      !given && !(k == "Movable" && sd.copying != .none)
    | none => false
  | .array u _ => lacksBound prog u k
  | .list u => k == "Deinitable" && lacksBound prog u k
  | _ => false

/-- The entries of a list of traits for `Movable` and `Deinitable` of a type of
the library that holds values of the types `ts`: it opts out of each that one
of them lacks (#2051). -/
def ownTraits (prog : Program) (ts : List Ty) : List Name :=
  ["Movable", "Deinitable"].map fun k => if ts.any (lacksBound prog · k) then "not " ++ k else k

/-- The name of the type `t` as a type argument of an instance, which
holds a `?` for a type that no instance takes. -/
def tyKey : Ty → String
  | .num t => t.key
  | .bool => "Bool"
  | .string | .str _ => "String"
  | .struct s => s
  | .list t => s!"List[{tyKey t}]"
  | .array t n => s!"Array[{tyKey t}, {n}]"
  | t@(.listIter u (.view _)) =>
    if isTextIter t then "?" else if isTextSpan t then "StringSpan[_]" else s!"Span[{tyKey u}]"
  | .noneType => "NoneType"
  | t => functionKey t

/-- The type arguments `as` that a call writes in brackets, `T=Int` among
them (`typeArgText`), in the order of the type parameters `tps`, which they
fill as arguments fill parameters (`bindArgs`): `_` stands for one left to
the call's arguments. When they do not fill them, the one that stands for the
reason, which `instanceError` reports. -/
def bindTypeArgs (tps : List Name) (as : List String) : List String :=
  let args := as.map fun a => match a.splitOn "=" with
    | [x, t] => (some x, t)
    | _ => (none, a)
  match bindArgs (tps.map ({ name := ·, default := some (.int 0) })) (args.map (·.1)) with
  | .ok filled => filled.map fun i => ((i.bind (args[·]?)).map (·.2)).getD "_"
  | .error (.unexpected x) => ["?" ++ x]
  | .error _ => ["?"]

/-- The function and the type arguments that the callee `f` names, when the
call's arguments give some of them: `f` is a generic function itself, or an
instance of one with a `_` (`bindTypeArgs`). -/
def inferredCallee (prog : Program) (f : Name) : Option (Name × List String) :=
  if (prog.generics.lookup f).isSome then some (f, []) else
    (decodeInstance f).filter (·.2.contains "_")

/-- The type that the written type argument `a` denotes, or the error of
a name of no type there: an integer literal, `None` or a trait is a value where a
type is expected (`typeArgumentMismatch`), and a name of nothing is
unknown (`nameError`). The program declares every other type of the library
that it writes with brackets. -/
def typeNameTy (prog : Program) (a : String) : Except CheckError Ty :=
  match a with
  | "Bool" => pure .bool
  | "String" => pure .string
  | _ =>
    if let some t := NumTy.ofKey? a then pure (.num t) else
    if let some t := preludeTy a then pure t else
    if a == "None" || !a.isEmpty && a.all Char.isDigit then throw typeArgumentMismatch else
    match nameError prog true a, findStruct prog a with
    | some e, _ => throw e
    | none, some sd => if sd.trait then throw typeArgumentMismatch else pure (.struct a)
    | none, none => throw typeArgumentMismatch
where
  /-- The type of the prelude, not a number, that `a` names alone, unless the
  program declares a struct of that name. -/
  preludeTy (a : String) : Option Ty :=
    if .struct a == errorTy prog then some (.struct a) else
    if (findStruct prog a).isSome then none else
    if a == "NoneType" then some .noneType else if a == "StaticString" then some staticText else none

/-- The type that the type argument `a` of an instance denotes: a list or an
array of the type inside its brackets (`tyKey`), or the type of its name
(`typeNameTy`), or a function type (`functionOfKey?`), `fuel` levels deep. -/
def typeTextTy (prog : Program) : Nat → String → Except CheckError Ty
  | 0, a => typeNameTy prog a
  | fuel + 1, a =>
    if let some t := functionOfKey? (splitTypeArgs 0 []) (typeTextTy prog fuel · |>.toOption) a then pure t else
    match decodeInstance a with
    | some ("List", [t]) => .list <$> typeTextTy prog fuel t
    | some ("Array", [t, n]) => match n.toNat? with
      | some n => (.array · n) <$> typeTextTy prog fuel t
      | none => throw typeArgumentMismatch
    | some ("StringSpan", ["_"]) => pure textSpan
    | some ("Span", [t]) => (.listIter · (.view .reading)) <$> typeTextTy prog fuel t
    | _ => typeNameTy prog a

/-- The type that the type argument `a` of an instance denotes
(`typeTextTy`), as deep as its text. -/
def typeArgTy (prog : Program) (a : String) : Except CheckError Ty :=
  typeTextTy prog a.length a

/-- The error of a call of the instance `f` that the program does not
declare, if `f` names an instance of a function: a type parameter
that the call's arguments leave unbound (`?`), or more type arguments than
parameters, is `arityMismatch`; a keyword that no type parameter takes is
`unexpectedKeyword` (`bindTypeArgs`, #1740); a type argument that is no type is its
error (`typeArgTy`), and one that does not meet a bound of its parameter
`typeMismatch`. -/
def instanceError (prog : Program) (f : Name) : Option CheckError := do
  let (g, args) ← decodeInstance f
  let tps ← prog.generics.lookup g <|> (prog.funs.find? (·.name == g)).map fun _ => []
  if let [a] := args then
    if a.length > 1 && a.startsWith "?" then return .unexpectedKeyword (a.drop 1).toString
  if args.contains "?" then return .arityMismatch g tps.length 0
  if args.length != tps.length then return .arityMismatch g tps.length args.length
  let rec firstError : List (String × Name × List Name) → Option CheckError
    | [] => if args.contains "_" then some (.arityMismatch g tps.length 0) else none
    | ("_", _) :: rest => firstError rest
    | (a, _, bs) :: rest => match typeArgTy prog a with
      | .error e => some e
      | .ok t => match bs.find? (!conformsTo prog t ·) with
        | some k => some (lackedTrait k t)
        | none => firstError rest
  firstError (args.zip tps)

/-- Whether `f` names an instance of a generic function of the program. -/
def isInstance (prog : Program) (f : Name) : Bool :=
  (decodeInstance f).any fun (g, _) => (prog.generics.lookup g).isSome

/-- The text `cs` of a type with each name that `σ` replaces, `word` holding
the name being read, reversed. -/
def renameTypes (σ : List (Name × String)) (word : List Char) : List Char → String
  | [] => let w := String.ofList word.reverse; (σ.lookup w).getD w
  | c :: cs =>
    if c.isAlphanum || c == '_' then renameTypes σ (c :: word) cs
    else
      let w := String.ofList word.reverse
      (σ.lookup w).getD w ++ c.toString ++ renameTypes σ [] cs

mutual
/-- The type `t` with each struct that `σ` names replaced by its type, also
in the name of a type of tuples (`tupleName`), which holds the names of its
elements' types. -/
def Ty.substStructs (σ : List (Name × Ty)) : Ty → Ty
  | .struct s => (σ.lookup s).getD (.struct (if isAppliedName s
      then renameTypes (σ.map fun (a, t) => (a, Print.tyText t)) [] s.toList else s))
  | .list t => .list (Ty.substStructs σ t)
  | .listIter t k => .listIter (Ty.substStructs σ t) k
  | .array t n => .array (Ty.substStructs σ t) n
  | .fn ps r effect => .fn (FnParams.substStructs σ ps) (Ty.substStructs σ r) effect
  | t => t

/-- The parameters `ps` of a function type with the structs `σ` replaced. -/
def FnParams.substStructs (σ : List (Name × Ty)) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps =>
    let u := Ty.substStructs σ t
    if x == some raisesName && u == errorType && t != u then FnParams.substStructs σ ps
    else .cons x c u (FnParams.substStructs σ ps)
end

/-- Whether an argument of the type `t` lacks the trait `k` although the type in
brackets has it: the value `None` is neither `Writable` nor `Defaultable`, and
`NoneType` is both. -/
def valueLacks (t : Ty) (k : Name) : Bool := t == .noneType && ["Writable", "Defaultable"].contains k

/-- The archetypes of the type parameters of the generic function `g`,
in order. -/
def archetypesOf (prog : Program) (g : Name) : List Name :=
  ((prog.generics.lookup g).getD []).map (archetypeName g ·.1)

/-- The generic method `S.m` that a call of the method `m` on a value of
the type `t`, a struct `S`, calls, if the program declares one. -/
def genericMethod (prog : Program) (t : Option Ty) (m : Name) : Option Name :=
  match t with
  | some (.struct s) => if (prog.generics.lookup (s ++ "." ++ m)).isSome then some (s ++ "." ++ m) else none
  | _ => none

/-- The type parameters `arch`, bound as `binds`, with those that the
parameter type `p` holds and `binds` lacks bound as the type `u` of an
argument has them: `p` is one itself, a type of tuples as `u` is, of
which each element binds, the type of a list, an array or a view, which
binds what the elements of `u` are (#1225), or another type of the library, of
which each field binds (#2059), `fuel` levels deep. -/
def bindTypes (prog : Program) (arch : List Name) :
    Nat → List (Name × Ty) → Ty → Ty → List (Name × Ty)
  | 0, binds, _, _ => binds
  | fuel + 1, binds, p, u =>
    match p, tupleTypes? prog p, tupleTypes? prog u with
    | .listIter p (.view _), _, _ => match u with
      | .list u | .array u _ | .listIter u (.view _) => bindTypes prog arch fuel binds p u
      | _ => binds
    | .struct a, none, _ =>
      if arch.contains a then if (binds.lookup a).isNone then binds ++ [(a, u)] else binds
      else match heldTy? prog p, heldTy? prog u with
        | some p, held => bindTypes prog arch fuel binds p (held.getD u)
        | none, _ => match findStruct prog a, u with
          | some sa, .struct b => match findStruct prog b with
            | some sb =>
              if !isAppliedName a || genericOf? a != genericOf? b || sa.fields.length != sb.fields.length then binds
              else (sa.fields.zip sb.fields).foldl (fun acc (p, u) => bindTypes prog arch fuel acc p.2 u.2) binds
            | none => binds
          | _, _ => binds
    | .list p, _, _ => match u with
      | .list u => bindTypes prog arch fuel binds p u
      | _ => binds
    | .array p _, _, _ => match u with
      | .array u _ => bindTypes prog arch fuel binds p u
      | _ => binds
    | .fn ps r _, _, _ => match u with
      | .fn us v _ =>
        let raised := ps.raised.toList.map (·, (Raising.ofFnTy u).errors)
        ((ps.unraised.types ++ [r]).zip (us.unraised.types ++ [v]) ++ raised).foldl
          (fun acc (p, u) => bindTypes prog arch fuel acc p u) binds
      | _ => binds
    | _, some ps, some us =>
      if ps.length != us.length then binds
      else (ps.zip us).foldl (fun acc (p, u) => bindTypes prog arch fuel acc p u) binds
    | _, _, _ => binds

/-- The instance that a call of the generic function `f`, or of one of which
it writes some type arguments (`inferredCallee`), runs, from the
types `ts` of its arguments, with its parameters (a method's after its
receiver, `genericParams`) and its result: each type
parameter takes the type argument written for it, or the type of the first argument whose parameter has its
type, or holds it as an element of a tuple, a list or a view (`bindTypes`), an integer
literal's as an `Int`. When the arguments are as many as
the parameters and each type parameter is bound to a type that meets its
bounds, the instance is that of those types; when one is left unbound, it
is `g[?]`, which the program never declares (`instanceError`). Otherwise
the call stays a call of `g`, whose arguments do not convert to its
parameters' archetypes, or are too few or too many, as it does when an
argument of no known type stands for a type parameter. -/
def genericCall (prog : Program) (f : Name) (ts : List (Option Ty)) :
    Option (Name × List Param × Ty) := do
  let (g, written) ← inferredCallee prog f
  let tps ← prog.generics.lookup g
  let fd ← genericDecl prog g
  let ps := genericParams g fd
  let arch := archetypesOf prog g
  guard (ps.length == ts.length)
  guard ((ps.zip ts).all fun (p, t) => t.isSome || !arch.any (Ty.struct · == p.ty))
  let given := (arch.zip written).filter (·.2 != "_")
  if given.any fun (_, a) => (typeArgTy prog a).toOption.isNone then return (f, ps, fd.result)
  let given := given.filterMap fun (a, w) => (typeArgTy prog w).toOption.map (a, ·)
  let binds := (ps.zip ts).foldl (fun acc (p, t) =>
    t.elim acc (bindTypes prog arch (Print.tyText p.ty).length acc p.ty)) given
  match arch.mapM (fun a => binds.lookup a) with
  | none =>
    guard (ps.all fun p => (bindTypes prog arch (Print.tyText p.ty).length [] p.ty p.ty).all fun (a, _) =>
      (binds.lookup a).isSome)
    pure (instanceName g ["?"], ps, fd.result)
  | some us =>
    -- No instance changes the elements of a view.
    let us := us.map fun
      | .listIter u (.view _) => Ty.listIter u (.view .reading)
      | u => u
    guard ((tps.zip us).all fun ((_, bs), u) => bs.all (conformsTo prog u ·) && !(tyKey u).contains '?')
    guard ((tps.zip (arch.zip us)).all fun ((_, bs), (a, u)) => (given.lookup a).isSome || !bs.any (valueLacks u))
    let σ := arch.zip us
    pure (instanceName g (us.map tyKey), ps.map fun (p : Param) => { p with ty := Ty.substStructs σ p.ty },
      Ty.substStructs σ fd.result)

end MojoGrimoire.Check
