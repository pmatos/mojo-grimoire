import MojoGrimoire.Comptime.Names
import MojoGrimoire.Comptime.Questions

/-!
What a program asks of a function with `reflect_fn[f]` (#1946).

`display_name()` is the name of `f` as the source writes it, without its struct
and its parameters, and `linkage_name()` that with the file, the struct and the
types of the arguments: `main::S::f(main::S, ::Bool)`. The parser writes
`get_function_name[f]()` and `get_linkage_name[f]()` as these two calls
(`Parse/SmallCalls.lean`).

The handle of a function is that of a type of which no program can write the
name, so that no other question is asked of it.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The name of the function that gives the handle of a function. -/
def reflectFunctionWord : Name := "reflect_fn"

/-- What the names of handles of functions begin with. -/
def functionHandlePrefix : String := "$function "

/-- The function whose handle the type `t` is. -/
def handledFunction? (t : Ty) : Option Name := match t with
  | .struct s => if s.startsWith functionHandlePrefix then some (String.ofList (s.toList.drop functionHandlePrefix.length)) else none
  | _ => none

/-- The method `S.m` that the function `g` is as a value (`methodConstant?`), of one of the structs
`structs`, and `g` itself when it is none. -/
def methodNamed (structs : List Name) (g : Name) : Name :=
  if !g.endsWith "__method" then g else
  (structs.find? (g.startsWith <| · ++ "__")).elim g fun s => s!"{s}.{((g.drop (s.length + 2)).dropEnd 8).toString}"

/-- What `reflect_fn` is with the arguments `args` in brackets: the handle of the
one function that they name. A method is named after its struct. -/
def reflectedFunction (r : Reader) (sc : Scope) (args : List BracketArg) : M Meaning := do
  let [(_, e)] := args | reject sc (.arityMismatch reflectFunctionWord 1 args.length)
  let handle (g : Name) : Meaning := .handle (.struct (functionHandlePrefix ++ g))
  let one (g : Name) (named : List FunDecl) (other : M Meaning) : M Meaning := match named with
    | [] => other
    | [_] => pure (handle g)
    | _ => reject sc (.ambiguousCall g)
  let value : M Meaning := do
    -- A static method of a struct with parameters.
    if let .place (.field q m) := e then
      if let some (.type (.struct x)) ← r.known sc q then return handle s!"{x}.{m}"
    match ← r.meaning { sc with static := true } .unknown e with
    | .value (.place (.var g)) _ => return handle (methodNamed ((← get).structs.map (·.1)) g)
    -- The function that a parameter holds is not known before the calls are.
    | .value _ (.fn ..) => if (← get).checking then pure (handle "$unknown") else reject sc .failedEvaluation
    -- Nor is what a parameter of an open type is.
    | .value _ t => if (← get).isOpenType t then pure (handle "$unknown") else reject sc .failedEvaluation
    | _ => outside "the name of this function"
  match e with
  | .place (.field (.var s) m) => match ← sourceStruct? s with
    | some sd =>
      if (sc.names.lookup s).isSome then value else
      -- A type that can be moved or copied has more than one initializer.
      if m == "__init__" && sd.conformances.any (["Movable", "Copyable", "ImplicitlyCopyable"].contains ·) then
        reject sc (.ambiguousCall m)
      let inits := if m == "__init__" then sd.replacedInits ++ sd.init.toList else []
      one (if inits.isEmpty then s ++ "." ++ m else m) (inits ++ sd.methods.filter (·.name == m))
        (outside "the name of this method")
    | none => value
  | .place (.var g) =>
    if (sc.names.lookup g).isSome then value else
    one g ((← get).source.funs.filter (·.name == g)) value
  | _ => value

/-- The type `t` as the name of a function of the program `prog` writes it,
`fuel` levels deep at most: a type of the prelude after `::`, and a struct of
the program after its file. -/
def linkageType (prog : Program) : Nat → Ty → Option String
  | 0, _ => none
  | fuel + 1, t => match t with
    | .num k => (typeText (fun _ _ => none) 2 (.num k)).map ("::" ++ ·)
    | .bool => some "::Bool"
    | .string => some "::String"
    | .noneType => some "None"
    | .list t => (linkageType prog fuel t).map fun s => s!"::List[{s}]"
    | .fn ps r _ => do
      let [t] := ps.toList.map (·.2.2) | none
      guard (appliedGeneric? r == some "Optional")
      (linkageType prog fuel t).map fun s => s!"::Optional[{s}]"
    | .struct s => do
      let _ ← findStruct prog s
      guard (prog.generics.lookup s).isNone
      pure s!"{prog.moduleOf s}::{writtenName prog.mark s}"
    | _ => none

/-- The full name of the function `fd` of the program `prog`, a method of the
struct `owner` if there is one. The result is not in it, nor is an `out`
parameter. A parameter that takes its argument over has a `$` after its type,
and one that only a keyword gives has its name in front. -/
def linkageName (prog : Program) (owner : Option Name) (fd : FunDecl) : Option String := do
  let markers := (prog.markers.lookup (owner.elim fd.name (s!"{·}.{fd.name}"))).getD {}
  let types ← (fd.params.zipIdx.filter (·.1.conv != .out)).mapM fun (p, i) => do
    guard (packOf? p.name).isNone
    let t ← linkageType prog 64 p.ty
    pure ((if markers.keywordOnly i then p.name ++ ":" else "") ++ t ++
      if p.conv == .owned || p.conv == .deinit then "$" else "")
  let struct := owner.elim "" fun s => writtenName prog.mark s ++ "::"
  pure s!"{prog.moduleOf (owner.getD fd.name)}::{struct}{writtenName prog.mark fd.name}({",".intercalate types})"

/-- What the call `reflect_fn[g].m()` is. -/
def askFunction (sc : Scope) (g m : Name) (brackets : List BracketArg) (args : List Expr) : M Expr := do
  if !brackets.isEmpty || !args.isEmpty then reject sc (.arityMismatch m 0 (brackets.length + args.length))
  let st ← get
  let p := st.source
  let text ← match m with
    | "display_name" =>
      let source := (st.instances.find? (·.2 == g)).elim g fun (key, _) => (key.splitOn "#").headD g
      pure (some (writtenName p.mark ((source.splitOn ".").getLastD source)))
    | "linkage_name" => pure (match g.splitOn "." with
      | [s, f] => do
        let sd ← p.structs.find? (·.name == s)
        guard ((signature? p s).all (·.params.isEmpty) && (signature? p s!"{s}.{f}").all (·.params.isEmpty))
        linkageName p (some s) (← sd.methods.find? (·.name == f))
      | _ => do
        guard ((signature? p g).all (·.params.isEmpty))
        linkageName p none (← p.funs.find? (·.name == g)))
    | _ => reject sc (.unknownAttribute "ReflectedFn" m)
  if st.checking then return ← symbolFor (.other s!"{m} of {g}") staticText
  let some text := text | outside "the full name of this function"
  pure (.str text)

end MojoGrimoire.Comptime
