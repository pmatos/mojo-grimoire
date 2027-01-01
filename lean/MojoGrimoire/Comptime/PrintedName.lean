import MojoGrimoire.Comptime.VectorTypes
import MojoGrimoire.Comptime.TraitParts
import MojoGrimoire.Core.ParameterText
import MojoGrimoire.Parse.Representation

/-!
The name with which a struct with parameters writes itself (#1814).

`Writable`'s default and `repr` write such a struct with what its parameters
are: `Box[SIMD[DType.int, 1]](x=1)`. A type stands there as it does deep in the
name of another type, so a struct of the program says its file, `Box[main.P]`,
but for the outermost one. A value says its type (`numberParameter`), and a
value of a struct is its fields in braces.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The number `n` as a parameter of the type `Int` writes it. -/
def lengthText (n : Nat) : Option String := numberParameter (.int .int) (.int (.ofInt .int n))

/-- The value `e` of the type `t` as the name of a struct of the program `prog`
writes it, `fuel` levels deep at most. A tuple holds its elements in one field.
A text ends in the character of code zero and says how many bytes it has before
that, and a number of lanes only its digits; a `String` says after it that its bytes are those of the program's text.
What is behind an address has no text: the elements of a list, an array or an
optional value. A list says twice how many elements it has. -/
def valueText (prog : Program) : Nat → Ty → Expr → Option String
  | 0, _, _ => none
  | fuel + 1, t, e => match t, e with
    | .num k, .num x => numberParameter k x
    | .num (.int k), .int n => numberParameter (.int k) (.int (.ofInt k n))
    | .struct "SIMDLength", e => (plainNorm e).int?.map toString
    | .bool, .bool b => some (if b then "True" else "False")
    | .struct "DType", .place _ => (knownMember? e).map fun (k, _) =>
      "DType." ++ (NumTy.ofDType? k).elim k (·.settled.dtypeName)
    | .string, .call "String" [.str s] => valueText prog fuel .string (.str s)
    | .string, .str s => do
      let size ← lengthText s.utf8ByteSize
      pure ("{\"" ++ s ++ "\x00\", " ++ size ++ ", " ++ (← lengthText (2 ^ 61)) ++ "}")
    | .listIter (.struct "$text") _, .str s => do
      let size ← lengthText s.utf8ByteSize
      pure ("{\"" ++ s ++ "\x00\", " ++ size ++ "}")
    | .list _, .list _ es => do
      let n ← lengthText es.length
      pure ("{{{<unprintable>}, {" ++ n ++ "}}, " ++ n ++ "}")
    | .array .., _ => some "{<unprintable>}"
    | .struct s, e => if isOptionalName s then some "{{{<unprintable>}}}" else do
      let args ← match e with
        | .call _ args | .list _ args => some args
        | _ => none
      let types ← match tupleTypes? prog t, findStruct prog s with
        | some ts, _ => some ts
        | none, some sd => if isAppliedName s then none else some (sd.fields.map (·.2))
        | none, none => none
      let args := args.filter fun a => !(a matches .call "Made__" [])
      guard (args.length == types.length)
      let parts ← (types.zip args).mapM fun (u, a) => valueText prog fuel u a
      let fields := "{" ++ ", ".intercalate parts ++ "}"
      pure (if isTupleName s then "{" ++ fields ++ "}" else fields)
    | _, _ => none

/-- The type `t` as inference holds it, which a program writes as the
application of a generic type of the library, and the program `prog` with the
types of tuples and optional values that it names declared. -/
def withLibraryTypes (prog : Program) (t : Ty) : Program × Ty :=
  let t := Ty.withTuples prog (Ty.bindBuiltin prog t)
  ((((Ty.structNames t).map heldStruct).filter isAppliedName).foldl (declareTuple [] 64) prog, t)

/-- Whether a value of the type `t` meets the bound `k` in the program `prog`
(`conformsTo`), where `declared` gives a type with those of the library that it names. -/
def meetsBound (prog : Program) (t : Ty) (k : Name) (declared : Ty → Program × Ty := withLibraryTypes prog) : Bool :=
  (namedTraits k).all fun k => (traitParts k 64 t).any fun ts => ts.all fun t =>
    let (prog, t) := declared t
    conformsTo prog t k

/-- What `withLibraryTypes` gives for the type `t` in the program so far, as `tell`
keeps it: the structs that the program has must be those of then. -/
def State.told? (st : State) (t : Ty) : Option (Program × Ty) :=
  (st.told.find? fun (u, sds, _) => u == t && (Parse.freshOnes Parse.sameShape sds st.out.structs).any (!·.contains true)
    && sds.length == st.out.structs.length).map (·.2.2)

/-- What `withLibraryTypes` gives for the type `t` in the program so far. -/
def State.withLibrary (st : State) (t : Ty) : Program × Ty := (st.told? t).getD (withLibraryTypes st.out t)

/-- Keeps what `withLibraryTypes` gives for the type `t`, about which several
questions follow. It only saves time. -/
def tell (t : Ty) : M Unit := modify fun st =>
  if (Ty.structNames t).isEmpty || (st.told? t).isSome then st else
  { st with told := (t, st.out.structs, withLibraryTypes st.out t) :: st.told.take 3 }

/-- The name of the struct `s` with the parameters `params` as it writes itself,
in the program `prog` that holds the structs these name; none for one that has a
parameter with no text here. A function has none in Mojo either, nor have the
values or types of a parameter that takes any number of them. `sig` declares the
parameters. -/
def printedName (prog : Program) (s : Name) (sig : CtSig) (params : List (Name × Meaning)) : Option String := do
  let texts ← params.mapM fun (x, m) =>
    let param := sig.params.find? (·.name == x)
    if param.any (·.kind == .variadic) then some "<unprintable>, {}" else match m with
    | .type t =>
      let (prog, t) := withLibraryTypes prog t
      typeText (structText prog 64) 2 t
    | .value (.place (.var _)) (.fn ..) => some "<unprintable>"
    | .value e t =>
      let (prog, t) := withLibraryTypes prog t
      -- A text of the compiler has the type of a `String` here.
      let view := t == .string && param.any fun p => p.ty != .string && p.bounds != ["String"]
      valueText prog 64 (if view then textSpan else t) e
    | _ => none
  pure s!"{(prog.shown.lookup s).getD (writtenName prog.mark s)}[{", ".intercalate texts}]"

/-- Whether the struct `sd` writes itself with its name, by `Writable`'s
default, and that has no text here. -/
def writesNoName (prog : Program) (sd : StructDecl) : Bool :=
  prog.shownName sd.name == "" && conformsTo prog (.struct sd.name) "Writable" &&
    !sd.methods.any (·.name == "write_to")

end MojoGrimoire.Comptime
