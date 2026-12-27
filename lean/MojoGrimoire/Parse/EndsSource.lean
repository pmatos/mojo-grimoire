import MojoGrimoire.Core.Dict
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Variant
import MojoGrimoire.Parse.ListSource

/-!
`c^.deinit_with(f)` with a closure `f`, for the types of the library that own other values (#2051).

A function ends such a value as its method `deinit_with` does, and gives each value that it holds to `f`,
with the variables that `f` refers to.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The statements that take each value out of `_this`, of the type `t`, and pass it on: `call` is the call of the
closure with the text of its arguments. Of a variant, `held` is the number of the type that the closure takes, among
`n` types; of a dictionary it tells whether the closure takes the key (1), the value (2) or both (3) over, or reads both of an entry that must be destroyed by a call (4). What it only reads dies
after the call, as what is left of the entry. `Opened` is a value whose parts move out one by one (`movesApart`). -/
def endedLines (t : Ty) (held n : Nat) (call : String → String) : Option (List String) :=
  match t with
  | .array _ n => some [s!"for _ in range({n}):", "    " ++ call "_this._takeFirst()"]
  | .struct s =>
    if isDictTy t then
      let start := ["for _ in range(len(_this._entries)):", "    var entry = _this._entries._take(0)"]
      some (start ++ match held with
        | 0 => ["    var taken = entry^", "    " ++ call "taken.key, taken.value", "    taken^._endLost()"]
        | 1 => ["    var Opened = entry^", "    " ++ call "Opened.key^, Opened.value"]
        | 2 => ["    var Opened = entry^", "    " ++ call "Opened.key, Opened.value^"]
        | 3 => ["    var Opened = entry^", "    " ++ call "Opened.key^, Opened.value^"]
        | _ => ["    var lost = entry^", "    " ++ call "lost.key, lost.value"])
    else if isSetTy t then some ["for _ in range(len(_this._entries)):", "    var key = _this._entries._take(0)",
      "    var taken = key^", "    " ++ call "taken^"]
    else if isOptionalName s then some ["if len(_this._held) != 0:", "    " ++ call "_this._held._takeFirst()"]
    else if isVariantName s then
      some ([s!"ref held = _this._held{held}[0]"] ++ ((List.range n).filter (· != held)).map (fun i => s!"_ = len(_this._held{i})") ++
        [call s!"_this._held{held}._takeFirst()"])
    else match genericOf? s with
      | some "Deque" => some ["for _ in range(len(_this._entries)):", "    " ++ call "_this._entries._take(0)"]
      | some "LinkedList" => some ["for _ in range(len(_this._entries)):", "    " ++ call "_this._taken(0)"]
      | some g =>
        if g == singleOwner then some [call "_this._start._take()", "_this._start._free()"]
        else if g == sharedOwner then
          some ["if _this._last():", "    " ++ call "Pointer(to=_this._cell[].value)._take()", "    _this._cell._free()"]
        else none
      | none => none
  | _ => none

/-- The function that ends a value of the type `t` with a closure of the type `M` (`endedLines`), whose call
also takes the variables `held` that it refers to, by name (`heldVars`). -/
def endedSource (t : Ty) (k n : Nat) (held : List (Bool × Name × Ty)) : Option String := do
  let (params, args) := heldTexts held
  let lines ← endedLines t k n fun given => s!"deinit_func.__call__({given}{args})"
  some (s!"\ndef F(deinit _this: T, deinit_func: M{params}):\n" ++ String.join (lines.map ("    " ++ · ++ "\n")))

end MojoGrimoire.Parse
