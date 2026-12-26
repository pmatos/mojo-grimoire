import MojoGrimoire.Comptime.VectorTypes
import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.Marks
import MojoGrimoire.Core.TypeLayout
import MojoGrimoire.Parse.IntrinsicSource

/-!
The bodies of the functions of `std.sys` that ask about the processor or run
an instruction of it (#1947), for each set of values of their parameters.

The declaration of `llvm_intrinsic` or `simd_width_of` says nothing of the
result, since that needs the name of the instruction or the layout of a type.
So the function gets its body here, where both are known, as if the program
had written it (`MojoGrimoire.Parse.intrinsicSource`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The number of bytes that a value of the type `t` takes, in the program
`out`. -/
def bytesOf (out : Program) (t : Ty) : Option Nat :=
  match t.vector? with
  | some v => some (numberBits v.lane / 8 * v.length)
  | none => (typeLayout (structLayouts out.structs) t).map (·.layout.size)

/-- The type of the result of an intrinsic, if it is one that these have. -/
def intrinsicResult (st : State) (t : Ty) : Option IntrinsicResult :=
  match t with
  | .struct s => match st.structs.lookup (heldStruct s) with
    | some ("_RegisterPackType", [(_, .type a), (_, .type b)]) => do pure (.pack (← vector? a) (← vector? b))
    | _ => (vector? t).map .one
  | _ => (vector? t).map .one
where
  /-- The vector type that `t` is, where a `Bool` is one of one lane. -/
  vector? (t : Ty) : Option VectorTy := if t == .bool then some ⟨.bool, 1⟩ else t.vector?

/-- The statements that the lines `ls` are. -/
def statementsOf (ls : List String) : Option (List Stmt) := do
  let p ← (parseRaw ("def f():\n" ++ String.join (ls.map ("    " ++ · ++ "\n")))).toOption
  (← p.funs.head?).body

/-- Whether the instruction `name` of `markInstructions` takes arguments of the
types `types` and gives a result of the type `res`. -/
def takesMark (name : Name) (types : List Ty) (res : Ty) : Bool :=
  match name, types with
  | "llvm.frameaddress", [n] | "llvm.frameaddress.p0", [n] => n == .num (.int .int32) && isPointer res
  | "llvm.stacksave", [] | "llvm.stacksave.p0", [] => isPointer res
  | "llvm.eh.sjlj.setjmp", [p] => isPointer p && res == .num (.int .int32)
  | "llvm.eh.sjlj.longjmp", [p] => isPointer p && res == .noneType
  | _, _ => false

/-- Whether the function `fd` of `std.sys` with the values `names` of its parameters is an
instruction of `markInstructions` with other types than its own (`takesMark`), or with a longer name than it
has: an error where a call is reached. -/
def misusesMark (fd : FunDecl) (names : List (Name × Meaning)) : Bool :=
  let mark : Bool := match names.lookup "intrin" with
    | some (.value (.str s) _) | some (.value (.call "String" [.str s]) _) =>
      markInstructions.any fun (f, _) => s == f || s == f ++ ".p0"
    | _ => false
  fd.name == "llvm_intrinsic" && mark

/-- The body of the function `fd` of `std.sys` whose parameters in brackets
have the values `names`, when the model has it. -/
def processorBody (st : State) (fd : FunDecl) (names : List (Name × Meaning)) : Option (List Stmt) := do
  let typeNamed (x : Name) : Option Ty := match names.lookup x with
    | some (.type t) => some t
    | _ => none
  let bytes : Option Nat := match typeNamed "T", names.lookup "dtype" with
    | some t, _ => bytesOf st.out t
    | none, some (.value e _) => (knownMember? e).map fun (k, _) => max ((NumTy.ofDType? k).elim 8 numberBits) 8 / 8
    | _, _ => none
  match fd.name with
  | "simd_width_of" =>
    let n ← bytes
    guard (n != 0)
    pure [.ret (some (.int (registerBytes / n)))]
  | "bit_width_of" => pure [.ret (some (.int ((← bytes) * 8)))]
  | "llvm_intrinsic" =>
    let some (.value e _) := names.lookup "intrin" | none
    let name ← literalText? e
    let res ← typeNamed "ResultType"
    if (markInstructions.lookup name).isSome then
      -- One that works on the run itself is like a function of C.
      let types ← fd.params.mapM fun p => match p.ty with
        | .struct t => typeNamed t
        | _ => none
      guard (takesMark name types res)
      let call : Expr := .callValue (.fn .nil fd.result .abiC) (.funRef (foreignName name))
        (fd.params.map fun p => .place (.var p.name))
      return if res == .noneType then [.expr call] else [.ret (some call)]
    if res == .noneType then
      guard (fd.params.isEmpty && ["donothing", "x86.sse2.pause"].contains (intrinsicBase name))
      return [.pass]
    let args ← fd.params.mapM fun p => match p.ty with
      | .struct t => (typeNamed t).bind intrinsicResult.vector?
      | _ => none
    -- A function of the program hides the one of the library.
    guard !(args.any (·.lane matches .float _) && st.source.funs.any (laneFunctions.contains ·.name))
    statementsOf (← intrinsicSource name args (← intrinsicResult st res))
  | _ => none
where
  /-- The text of a literal, or of a constant that is one. -/
  literalText? : Expr → Option String
    | .str s | .call "String" [.str s] => some s
    | _ => none

/-- Whether the run of code that may call `names` may reach an instruction
that only the processor of the program has, by the names of the instances of
`llvm_intrinsic`. A computation of compile time cannot run one. -/
def needsProcessor (st : State) (names : List Name) : Bool :=
  st.instances.any fun (key, x) => key.startsWith "llvm_intrinsic#" && names.contains x &&
    ((key.splitOn "\"llvm.x86.").length > 1 || markInstructions.any fun (f, _) => (key.splitOn s!"\"{f}\"").length > 1)

end MojoGrimoire.Comptime
