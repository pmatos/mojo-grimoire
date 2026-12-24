import MojoGrimoire.Check.Decorators
import MojoGrimoire.Check.LibraryForeign
import MojoGrimoire.Check.Transfer

/-!
The bodies that calls and the ends of values run, which the instantiation phase
records so that it checks them in the order in which Mojo does (#121). The use of a
function that is `@unavailable` is an error of the type phase (#1819).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The body that a call of `f` instantiates, if it has one: the function
`f`, the `__init__` that a construction `f` calls, or the method that
`f` names (`methodCallee`). -/
def calleeBody (prog : Program) (f : Name) : Option Name :=
  let f := calleeName f
  if (findFun prog f).isSome then some f
  else if let some sd := calleeStruct prog f then sd.init.map fun fd => methodCallee sd.name fd.name
  else (calleeMethod f).map fun (s, m, _) => methodCallee s m

/-- Records the call of the body `f` instantiates (`calleeBody`), or those of C
functions that the library's `f` makes, in the instantiation phase. In the type phase, rejects the use of an `@unavailable` function
(#1819). -/
def instCall (prog : Program) (f : Name) : CheckM Unit := do
  if (← get).phase == .type && !prog.decorators.isEmpty then
    if let some b := calleeBody prog f then
      if isUnavailable prog b then throw (.unavailableFunction (baseName b))
  unless (← get).phase == .inst do return
  if let some b := calleeBody prog f then instRecord (.call b) else (libraryCalls f).forM instRecord

/-- The destructor that destroying a value of type `t` calls: the
`__deinit__` that its struct declares, or else the one that the compiler
synthesizes, `__del__`, which destroys its fields; for a list or an array,
its elements'. -/
def destructorOf (prog : Program) : Ty → Option Name
  | .struct s => some (methodCallee s
      (if ((findStruct prog s).bind (·.deinit)).isSome then "__deinit__" else "__del__"))
  | .list u | .listIter u .consuming | .array u _ => destructorOf prog u
  | _ => none

/-- Records the call of the destructor that destroying the value in `p`
makes (`destructorOf`), in the instantiation phase. -/
def dropCall (prog : Program) (p : Place) : CheckM Unit := do
  unless (← get).phase == .inst do return
  if let some d := destructorOf prog (← placeTy prog p) then instRecord (.call d)

end MojoGrimoire.Check
