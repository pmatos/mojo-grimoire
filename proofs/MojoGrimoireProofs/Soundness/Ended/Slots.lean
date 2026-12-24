import MojoGrimoire.Elab.Strip
import MojoGrimoire.Interp.Eval
import MojoGrimoire.Soundness.Statement
import MojoGrimoireProofs.Soundness.Solo

/-!
What the check of a program's ends knows of its variables (`Held`): whether each surely
holds a value, and what is in a struct; and how reads and ends change it.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Elab

/-- What the check knows of a struct: its fields, down to the numbers and truth values in it (`leaf`), with
whether each surely holds a value. The end of the fields names the struct. -/
inductive Parts where
  | leaf (full : Bool)
  | done (s : Name)
  | field (f : Name) (part rest : Parts)
  deriving DecidableEq

/-- Whether a struct has the field `f`. -/
def Parts.has : Parts → Name → Bool
  | .field g _ r, f => f == g || r.has f
  | _, _ => false

/-- The field `f` of a struct, which has only one of that name. -/
def Parts.get : Parts → Name → Option Parts
  | .field g a r, f => if f == g then if r.has f then none else some a else r.get f
  | _, _ => none

/-- The parts once `k` changes those of the field `f`. -/
def Parts.set (f : Name) (k : Parts → Parts) : Parts → Parts
  | .field g a r => if f == g then .field g (k a) r else .field g a (r.set f k)
  | t => t

/-- The same parts, each of which surely holds a value, or may hold none. -/
def Parts.all (b : Bool) : Parts → Parts
  | .leaf _ => .leaf b
  | .done s => .done s
  | .field f a r => .field f (a.all b) (r.all b)

/-- Whether no field is a struct with no fields, which nothing tells from one that holds no value yet. -/
def Parts.solid : Parts → Bool
  | .field _ (.done _) _ => false
  | .field _ a r => a.solid && r.solid
  | _ => true

/-- The struct whose parts these are. -/
def Parts.struct? : Parts → Option Name
  | .leaf _ => none
  | .done s => some s
  | .field _ _ r => r.struct?

/-- A struct of the program that values of it need no function to move, copy or end, and that
names no origins. -/
def plainStruct (p : Program) (s : Name) : Option StructDecl := (p.structs.find? (·.name == s)).filter fun sd =>
  sd.deinit.isNone && sd.copyInit.isNone && sd.moveInit.isNone && !sd.registerPassable && !s.endsWith "}"

/-- The fields of the struct `s`, whose parts `of` gives for a type. -/
def fieldParts (of : Ty → Option Parts) (s : Name) : List (Name × Ty) → Option Parts
  | [] => some (.done s)
  | (f, t) :: fs => (of t).bind fun a => (fieldParts of s fs).map (.field f a)

/-- The parts of a value of the type `t`, all of which hold values: none when it has a part that is no number,
truth value or plain struct. Structs lie at most `n` deep. -/
def partsOf (p : Program) : Nat → Ty → Option Parts
  | 0, _ => none
  | n + 1, t => match t with
    | .int | .bool => some (.leaf true)
    | .struct s => (plainStruct p s).bind fun sd => fieldParts (partsOf p n) s sd.fields
    | _ => none

/-- The parts of a value of the struct `s`. -/
def structParts (p : Program) (s : Name) : Option Parts := partsOf p (p.structs.length + 1) (.struct s)

/-- What the check knows of a variable: whether it surely holds a value, whether its type is a list, and its
parts when it is a struct, which no end names; and whether that is the struct that an initializer makes (`mine`). -/
structure Slot where
  full : Bool
  list : Bool := false
  parts : Option Parts := none
  mine : Bool := false
  deriving DecidableEq

/-- The variables in scope, innermost first. -/
abbrev Held := List (Name × Slot)

/-- Whether the variable `x` surely holds a value: none when no variable has that name, or it is a struct. -/
def Held.full : Held → Name → Option Bool
  | [], _ => none
  | (y, c) :: h, x => if x == y then if c.parts.isSome then none else some c.full else Held.full h x

/-- The parts of the struct `x`. -/
def Held.parts : Held → Name → Option Parts
  | [], _ => none
  | (y, c) :: h, x => if x == y then c.parts else Held.parts h x

/-- Whether `x` is the struct that an initializer makes. -/
def Held.mine : Held → Name → Bool
  | [], _ => false
  | (y, c) :: h, x => if x == y then c.mine else Held.mine h x

/-- The variables once the parts of the struct `x` have changed by `k`. -/
def change (x : Name) (k : Parts → Parts) : Held → Held
  | [] => []
  | (y, c) :: h => if x == y then (y, { c with parts := c.parts.map k }) :: h else (y, c) :: change x k h

/-- The variables once the parts at a place, a field of a struct, have changed by `k`. -/
def changeAt (h : Held) : Place → (Parts → Parts) → Held
  | .var x, k => change x k h
  | .field p f, k => changeAt h p (·.set f k)
  | _, _ => h

/-- The variable of a place. -/
def root : Place → Name
  | .var x => x
  | .field p _ | .index p _ | .transferred p => root p
  | .deref .. => ""

/-- The parts of the struct at a place: a variable, or a field of one. A field is not `_len`, which a list has too. -/
def Held.at (h : Held) : Place → Option Parts
  | .var x => h.parts x
  | .field p f => if f == "_len" then none else (h.at p).bind (·.get f)
  | _ => none

/-- Whether the type of the variable `x` is a list. -/
def Held.list : Held → Name → Bool
  | [], _ => false
  | (y, c) :: h, x => if x == y then c.list else Held.list h x

/-- A read of `x`, which must hold a value. -/
def read (x : Name) (h : Held) : Option Held := if h.full x == some true then some h else none

/-- The variable `x`, the innermost of that name, holds a value or none. -/
def set (x : Name) (b : Bool) : Held → Held
  | [] => []
  | (y, c) :: h => if x == y then (y, { c with full := b }) :: h else (y, c) :: set x b h

/-- The end of a place, which must be a variable that holds a value. -/
def drop (h : Held) (p : Place) : Option Held :=
  match p with | .var x => (read x h).map (set x false) | _ => none

/-- The ends of places, in turn. -/
def drops (ps : List Place) (h : Held) : Option Held := ps.foldlM drop h

/-- What surely holds in both of two states of the same variables. -/
def join (a b : Held) : Held := a.zipWith (fun (x, c) (_, d) => (x, ⟨c.full && d.full, c.list && d.list, c.parts, c.mine⟩)) b

/-- The names of the variables, with the parts of those that are structs. -/
def names (h : Held) : List (Name × Option Parts × Bool) := h.map fun (x, c) => (x, c.parts, c.mine)

/-- What holds after either of two ways, which have the same variables. -/
def joined (a b : Held) : Option Held := if names a = names b then some (join a b) else none

/-- What is left to read of an operand once every operand is evaluated. -/
structure Late where
  name : Name
  ends : List Place

/-- A read of `x` or, when it is a struct, of a field, which always holds a value. -/
def reads (x : Name) (h : Held) : Option Held := if (h.parts x).isSome then some h else read x h

/-- The late read of an operand and the ends after it. -/
def Late.load (l : Late) (h : Held) : Option Held := reads l.name h >>= drops l.ends

/-- The late reads of operands, in turn. -/
def loads : List (Option Late) → Held → Option Held
  | [], h => some h
  | none :: ls, h => loads ls h
  | some l :: ls, h => l.load h >>= loads ls

end MojoGrimoire.Soundness.Ended
