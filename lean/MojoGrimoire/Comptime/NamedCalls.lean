import MojoGrimoire.Comptime.StructBrackets
import MojoGrimoire.Comptime.ByteOrder
import MojoGrimoire.Comptime.ValueBrackets
import MojoGrimoire.Comptime.OrderingValues
import MojoGrimoire.Comptime.Clauses
import MojoGrimoire.Comptime.Rebind
import MojoGrimoire.Comptime.LambdaArguments
import MojoGrimoire.Comptime.LambdaOrder
import MojoGrimoire.Comptime.Lambdas
import MojoGrimoire.Comptime.PackValues
import MojoGrimoire.Comptime.RefusedCalls
import MojoGrimoire.Comptime.Globals
import MojoGrimoire.Comptime.HeldArguments
import MojoGrimoire.Comptime.OpenCalls
import MojoGrimoire.Comptime.ValueCalls
import MojoGrimoire.Comptime.CasePatterns
import MojoGrimoire.Comptime.TypeExpressions
import MojoGrimoire.Comptime.PatternValues
import MojoGrimoire.Comptime.LibraryBrackets
import MojoGrimoire.Comptime.LibraryExtensions
import MojoGrimoire.Comptime.MlirConstants

/-!
The calls of a name in a program, with every name of compile-time code
replaced by what it stands for (`callStep`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- One step of the reading of a call of the name `f`. -/
def callStep (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M Expr := do
  if f == unpackCall then return .call f (← args.mapM (r.expr sc))
  if f.startsWith "`mlir" then return ← mlirStep r sc f args
  if let some e ← patternAnswer? r sc f args then return e
  if let ([.place q], true) := (args, ["len", "repr", "String"].contains f && (sc.names.lookup f).isNone) then
    if let some m@(.pack p n _) ← r.known sc q then
      if f == "String" then return ← (← writtenArgs r sc args).headD (.int 0) |> r.expr sc
      if f == "repr" then
        if let some q ← unwritable sc (packPlaces p n) then return .call f [.place q]
        let ts ← (packPlaces p n).mapM fun q => do pure ((← typeOf sc (.place q)).getD .unknown)
        return packRepr p ts !(← get).checking
      if sc.static then return ← erroneous sc (dynamicError (placeRoot q))
      return (← packSize? m).getD (.int n)
    if let some e := ((← r.known sc q).bind heldValues?).bind fun (t, es) => callOnValues f t es then return ← r.expr sc e
    if f == "len" then
      if let some m@(.types ..) ← r.known sc q then return (← packSize? m).getD (.int 0)
  if let some e ← lackedByValues r sc f args then return ← erroneous sc e
  if let some e ← indexCall? r sc (.call f args) then return e
  let args ← packArgs r sc f (← spreadArgs r sc f args)
  if f == ctValueCall then
    let [e] := args | outside "`comptime` with no value"
    return ← use r sc "" (← r.meaning { sc with static := true } .unknown e)
  if f == "conforms_to" then
    if let [a, b] := args then
      -- The type itself has no trait, but a parameter that stands for it does (#2505).
      if a == .place (.var machineIndexName) then return .bool false
      match ← r.meaning sc .unknown a, ← r.meaning sc .unknown b with
      | .type t, .traits ks => return ← conforms t ks sc.within.name
      | .type _, .type (.struct k) | .type _, .family k .. => return ← erroneous sc (.traitConformance k k)
      | _, _ => pure ()
  if f == "len" then
    if let [a] := args then
      let list := match a with
        | .place _ | .method _ "field_types" [] => true
        | _ => false
      if list then if let .ok (.fieldTypes t, st) := (r.meaning sc .unknown a).run (← get) then
        set st
        return ← fieldCount sc t
  if let some k := (dtypeName? (.call f args)).filter fun k => (dtypeCodes.lookup k).isSome then
    -- Where it stands tells its type, once inference knows it.
    if (← sourceStruct? "DType").any isLibraryDType then
      let _ ← runningDType r (dtypeValue k)
  if (loopBinding? f).isSome then
    if let [bound, source, rest] := args then return ← clauseStep r sc f bound source rest
  let f := sc.real f
  let (called, after) := match bracketed? (.var f) with
    | some (g, given) => (sc.real g, given)
    | none => (f, [])
  let args ← lambdasInOrder r sc (mayRun called after) args
  let args ← withLambdas r sc (namedCallees r sc called after) args
  let args' := args.mapM (r.expr sc)
  if let some g ← tableMaker? r sc f then return .call g (← args')
  if f != "Self" && baseName f == "Self" then
    -- An initializer that a case of the type calls (#1810).
    if let some (.type (.struct x)) ← r.known sc (.var "Self") then
      return .call (x ++ (f.drop 4).toString) (← args')
  if let some e ← casePattern? r sc f args then return e
  let e : Expr := .call f args
  if f.startsWith "$" && called != addressCallee && (sc.names.lookup f).isNone then
    -- A function of the library under a name that no program can write (#1821).
    requestPlain r f
    return knownChain f (← args')
  match sc.names.lookup f with
  | some .dynamic =>
    if sc.static then return ← erroneous sc (dynamicError f)
    return ← callValueAt r sc (.var f) [] args
  | some (.held p) =>
    if sc.static then return ← erroneous sc (dynamicError f)
    return ← callValueAt r sc p [] args
  | some .uncaptured => return ← use r sc f .uncaptured
  | _ => pure ()
  let open_ : M (Option Expr) := do
    let some (m, brackets) ← openCallee r sc (.var f) | return none
    return some (← callNamed r sc called (Print.exprText 0 e) m brackets (← args'))
  match bracketed? (.var f) with
  | some (g, brackets) =>
    if ← callsForeign sc g then return ← foreignCall r sc brackets args
    if g == addressCallee then return ← addressCall r sc brackets args
    if ← callsGlobal sc g then return ← globalCall r sc brackets args
    if let some e ← rebindCall? r sc g brackets args then return e
    if let some e ← libraryCall? r sc f g brackets args then return e
    if let some e ← bracketCall? r sc g brackets args then return e
    let g := sc.real g
    if sc.static && (sc.names.lookup g).any (·.isVariable) then return ← erroneous sc (dynamicError g)
    if let some p ← openClosure? r sc (.var g) then return ← callValueAt r sc p brackets args
    if let some g ← anyLengthCallee? r sc f then return .call g (← args')
    if let some e ← open_ then return e
    if let some e ← refusedBrackets sc g brackets then return ← erroneous sc e
  | none =>
    if ← callsForeign sc f then return ← foreignCall r sc [] args
    if ← callsGlobal sc f then return ← globalCall r sc [] args
    if ← needsDictionary sc f then return ← erroneous sc (dynamicError f)
    if let some e ← open_ then return e
  match ← r.known sc (.var f) with
  | some (.value (.place (.var g)) t) => do
    requestPlain r g
    callOf r sc f (Print.exprText 0 e) (.value (.place (.var g)) t) (← args')
  | some m => callOf r sc f (Print.exprText 0 e) m (← args')
  | none => pure (.call (← vectorCallee r sc f) (← args'))

end MojoGrimoire.Comptime
