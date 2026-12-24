import MojoGrimoire.Check.SystemCalls
import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Parse.InputSource
import MojoGrimoire.Parse.Stmt

/-!
The questions that a program asks about its build (#1947), as declarations
in the language itself.

`is_defined` and its relatives read the flags of the build, and
`CompilationTarget` tells the machine it is for. Each is an ordinary function
that gives one answer in one build, so a declaration that returns the answer
says all there is to say: the compiler checks a program without looking into
the function, and a branch that the answer does not choose is never run. The
build of the model has no flags, and is for Linux on a plain x86-64 processor
(`tests/sweep/build-questions/README.md`).

`inlined_assembly` and `llvm_intrinsic` are here too. A program may hold calls
of them in the branches for other processors. What such a call does is not
modelled: a program that reaches one is outside the subset
(`MojoGrimoire.Core.machineFunctions`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What the processor of the build can do, as `_has_feature` names it: what
every x86-64 processor can. -/
def processorFeatures : List String := ["mmx", "sse", "sse2", "fxsr", "cx8", "cmov", "x87"]

/-- The flags that the compiler itself gives every build. -/
def standingFlags : List String := ["__OPTIMIZATION_LEVEL", "__SANITIZE_ADDRESS"]

/-- An expression that tells whether `name` is one of `xs`. -/
def isOneOf (xs : List String) : String := " or ".intercalate (xs.map fun x => s!"name == \"{x}\"")

/-- `CompilationTarget`: the methods that are true for the build, those that
are false, and those that need a name. -/
def targetSource : String :=
  let method (answer : String) (m : String) := s!"\n    @staticmethod\n    def {m}() -> Bool:\n        return {answer}\n"
  "struct CompilationTarget(ImplicitlyCopyable):
    def __init__(out self):
        pass

    def is_gpu(self) -> Bool:
        return False

    @staticmethod
    def current() -> Self:
        return Self()

    @staticmethod
    def is_triple[name: StaticString]() -> Bool:
        return name == \"x86_64-unknown-linux-gnu\"

    @staticmethod
    def _has_feature[name: StaticString]() -> Bool:
        return " ++ isOneOf processorFeatures ++ "

    @staticmethod
    def unsupported_target_error[*, operation: StaticString = \"\", note: StaticString = \"\"]():
        comptime assert False
" ++ String.join (["is_linux", "is_x86"].map (method "True")) ++
    String.join (["is_macos", "is_arm", "is_riscv", "is_rv32", "is_rv64", "is_neoverse_n1",
      "is_apple_silicon", "is_apple_m1", "is_apple_m2", "is_apple_m3", "is_apple_m4", "is_apple_m5", "is_apple_m6",
      "has_sse4", "has_avx", "has_avx2", "has_avx512f", "has_fma", "has_vnni", "has_intel_amx",
      "has_neon", "has_neon_int8_dotprod", "has_neon_int8_matmul"].map (method "False"))

/-- `inlined_assembly` or `llvm_intrinsic` for calls with `n` arguments, whose
types are open: `text` is the name of its first parameter, and `more` those
that only a name reaches. -/
def machineSource (f text more : String) (n : Nat) : String :=
  let types := (List.range n).map fun k => s!"T{k}: AnyType, "
  let args := (List.range n).map fun k => s!"a{k}: T{k}"
  s!"def {f}[{String.join types}{if n == 0 then "" else "//, "}{text}: StaticString, ResultType: " ++
    s!"TrivialRegisterPassable, *Ts: AnyType, {more}has_side_effect: Bool = True]({", ".intercalate args}) -> ResultType:\n" ++
    "    while True:\n        pass\n"

/-- The text of the name `x` of `std.sys` for a file whose calls of it have the
numbers `ns` of arguments. -/
def buildSource (x : Name) (ns : List Nat) : String :=
  match x with
  | "CompilationTarget" => targetSource
  | "is_defined" => "def is_defined[name: StaticString]() -> Bool:\n    return " ++ isOneOf standingFlags ++ "\n"
  | "get_defined_bool" => "
def get_defined_bool[name: StaticString, default: Bool = False]() -> Bool:
    return default
"
  | "get_defined_int" => "
def get_defined_int[name: StaticString]() -> Int:
    comptime assert False
    return 0

def get_defined_int[name: StaticString, default: Int]() -> Int:
    return default
"
  | "inlined_assembly" => String.join (ns.map (machineSource x "asm" "constraints: StaticString, "))
  | "llvm_intrinsic" => String.join (ns.map (machineSource x "intrin" ""))
  | x => s!"def {x}() -> Bool:\n    return False\n"

/-- The number of the arguments without a name in the parentheses whose `(`
the tokens `ts` follow. -/
def argumentCount (ts : List Token) : Nat :=
  let rec go (depth count : Nat) (starts : Bool) : List Token → Nat
    | [] => count
    | t :: ts =>
      let closes := t.tok == .sym ")" || t.tok == .sym "]" || t.tok == .sym "}"
      if closes && depth == 0 then count else
      let count := if starts && ts.head?.all (·.tok != .sym "=") then count + 1 else count
      let depth := if closes then depth - 1
        else if t.tok == .sym "(" || t.tok == .sym "[" || t.tok == .sym "{" then depth + 1 else depth
      go depth count (depth == 0 && t.tok == .sym ",") ts
  go 0 0 true ts

/-- The numbers of arguments of the calls `f[…](…)` among the tokens `toks`,
each once, or 0 when there is none. -/
def callCounts (f : Name) (toks : List Token) : List Nat :=
  let rec go : List Token → List Nat
    | [] => []
    | t :: ts =>
      let after : List Token := if t.tok == .ident f && ts.head?.any (·.tok == .sym "[") then
          ((closedBrackets 0 ts).map (·.2)).getD [] else []
      match after with
      | ⟨.sym "(", _⟩ :: args => argumentCount args :: go ts
      | _ => go ts
  let ns := (go toks).eraseDups
  if ns.isEmpty then [0] else ns

/-- The program `prog`, parsed from the tokens `toks`, with the declaration of
each question about the build and of each helper (`helperSources`) that it
imports (`Program.imported`), after its own. -/
def withBuildSources (toks : List Token) (prog : Program) : Program :=
  let asked := prog.imported.filter fun x => buildFunctions.contains x || machineFunctions.contains x
  let helpers := helperSources toks prog
  if asked.isEmpty && helpers.isEmpty then prog else
  match parseRaw ("\n".intercalate (helpers ++ asked.map fun x => buildSource x (callCounts x toks))) with
  | .error _ => prog
  | .ok own =>
    let prog := if helpers.isEmpty then prog else mapFuns prog (FunDecl.mapIn id (bindDiscovery toks))
    -- A suite reads the arguments of the program, and what measures a function
    -- the clock, which the program itself need not import.
    let own := mapFuns own (FunDecl.mapIn id fun
      | .call "_arguments" [] => .call argumentsVar []
      | .call "perf_counter_ns" [] => .call (Check.systemCallee "perf_counter_ns") []
      | .call "sleep" [e] => .call (Check.systemCallee "sleep") [e]
      | e => e)
    let shifted := own.order.map fun
      | .struct i ms => Decl.struct (i + prog.structs.length) ms
      | .func i => .func (i + prog.funs.length)
    { prog with
      structs := prog.structs ++ own.structs
      funs := prog.funs ++ own.funs
      order := prog.order ++ shifted
      generics := prog.generics ++ own.generics
      defaults := prog.defaults ++ own.defaults
      markers := prog.markers ++ own.markers
      signatures := prog.signatures ++ own.signatures
      constants := prog.constants ++ own.constants.filter (·.owner.isSome) }

end MojoGrimoire.Parse
