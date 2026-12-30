import MojoGrimoire.Interp.SystemCall

/-!
The C functions that copy the number of an open file and change its flag (#2509): `dup`, `dup2`
and `fcntl`.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- A copy of the number `d`, the lowest free one from `least` on. -/
def copyDescriptor (d : Int) (least : Nat) (closesOnExec : Bool) : EvalM Int :=
  onDescriptor d fun d s => match s.duplicate d least closesOnExec with
    | .done (n, s) => .done (n, s)
    | .failed e => .failed e
    | .outside what => .outside what

/-- `dup2(d, n)`: `n` is then a copy of `d`, and what it was before is closed. -/
def copyDescriptorTo (d n : Int) : EvalM Int := do
  if n ≥ 1024 then throw (.outside "a number of a file from 1024 on")
  onDescriptor d fun d s =>
    if n < 0 then .failed .badDescriptor
    else if n == d then .done (n, s)
    else match s.copyTo d n.toNat false with
      | .done s => .done (n, s)
      | .failed e => .failed e
      | .outside what => .outside what

/-- `fcntl(d, what, x)`: a copy of `d` from the number `x` on, or the flag with which another program does
not get `d`. -/
def controlDescriptor (d what : Int) (x : Option Int) : EvalM Int := do
  let given : EvalM Nat := match x with
    | some x => if x < 0 then throw (.outside "such a number for `fcntl`") else pure x.toNat
    | none => throw (.outside "too few arguments of the C function `fcntl`")
  match what with
  | 0 => copyDescriptor d (← given) false
  | 1030 => copyDescriptor d (← given) true
  | 1 => onDescriptor d fun d s => .done (if (s.opened.lookup d).any (·.access.closesOnExec) then 1 else 0, s)
  | 2 =>
    let x ← given
    onDescriptor d fun d s => match s.copyTo d d (x % 2 == 1) with
      | .done s => .done (0, s)
      | .failed e => .failed e
      | .outside what => .outside what
  | _ => throw (.outside s!"`fcntl` with the command {what}")

end MojoGrimoire.Interp
