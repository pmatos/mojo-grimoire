import MojoGrimoire.Check.HashCalls

/-!
The calls that read or change what a program finds around it (#1906,
`MojoGrimoire.Core.System`), which no program can write: a call of a function
of `std.os` or `std.time` becomes one.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The callee that stands for the library's function `f`. -/
def systemCallee (f : Name) : Name := "$system$" ++ f

/-- The form of `sleep` for a whole number of seconds. -/
def wholeSleep : Name := "sleep whole"

/-- The function that the callee `f` stands for, if it is a `systemCallee`. -/
def systemCall? (f : Name) : Option Name :=
  if f.startsWith "$system$" then some (f.drop "$system$".length).toString else none

/-- The signature of the function `f` of `std.os` or `std.time`. `sleep` has
one for each of its two declarations. A call of `argv` reaches this only with
arguments, which it does not take. -/
def systemFunctionSig (f : Name) : Option Signature :=
  match f with
  | "getenv" => some (taking [(.owned, "name", .string), (.read, "default", .string)] .string)
  | "setenv" => some (taking [(.owned, "name", .string), (.owned, "value", .string), (.read, "overwrite", .bool)] .bool)
  | "unsetenv" => some (taking [(.owned, "name", .string)] .bool)
  | "perf_counter_ns" | "monotonic" => some (taking [] .int)
  | "global_perf_counter_ns" => some (taking [] (.num (.int .uint64)))
  | "perf_counter" => some (taking [] (.num (.float .float64)))
  | "argv" => some (taking [] (.list .string))
  | "sleep" => some (taking [(.read, "sec", .num (.float .float64))] .noneType)
  | "sleep whole" => some (taking [(.read, "sec", .int)] .noneType)
  | _ => none
where
  /-- The signature of a function with these parameters and the result `r`. -/
  taking (ps : List (Conv × Name × Ty)) (r : Ty) : Signature :=
    ⟨none, ps.map fun (c, x, t) => ⟨c, x, t⟩, r, none, false⟩

/-- The signature of the callee `f` when it is one of these calls. -/
def systemSig (f : Name) : Option Signature := (systemCall? f).bind systemFunctionSig

end MojoGrimoire.Check
