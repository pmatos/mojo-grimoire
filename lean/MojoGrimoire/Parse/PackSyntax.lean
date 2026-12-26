import MojoGrimoire.Core.Formal
import MojoGrimoire.Parse.Words

/-!
What stands before the type of a parameter in a function type: its convention, and
the `*` or `**` of one that takes any number of arguments, `def(*Int, var **k: Int) thin` (#1917).

In a generic function one may have a type for each argument, `def(*a: *Ts) thin`. One with no name, `*Int`, must be the first parameter of the list, and those after it need names.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads the convention of a parameter of a function type, if one is
next: `mut`, `var`, `imm` or `ref`. As in a declaration, `read` is an error.
A parameter that is `ref` makes the type one with parameters in brackets (#934), and
cannot take any number of arguments, `ref *a`. The
model reads no other convention there: the compiler rejects `out` beside a
result and `deinit` (#418). -/
def fnConv : P (Option Conv) := do
  match ← peek with
  | some (.ident "read") => fail "`read` was removed; use `imm`"
  | some (.ident "imm") => let _ ← next; pure (some .read)
  | some (.ident "mut") => let _ ← next; pure (some .mutable)
  | some (.ident "var") => let _ ← next; pure (some .owned)
  | some (.ident "ref") =>
    let _ ← next
    if (← peek) == some (.sym "*") then fail "variadic isn't supported with this convention"
    pure (some .ref)
  | some (.ident k) =>
    if ["out", "deinit"].contains k then fail s!"a function type with a `{k}` parameter"
    else pure none
  | _ => pure none

/-- Whether a parameter with a name is next in the parameters of a function type, after
its convention and a `*` or `**`. -/
def atNamed : P Bool := do
  let toks := ((← get).toks.take 4).map (·.tok)
  let toks := match toks with
    | .ident k :: rest => if ["imm", "mut", "var", "ref"].contains k && rest.head? != some (Tok.sym ":") then rest else toks
    | _ => toks
  let toks := match toks with
    | .sym s :: rest => if s == "*" || s == "**" then rest else toks
    | _ => toks
  return match toks with
    | .ident _ :: .sym c :: _ => c == ":"
    | _ => false

/-- Whether a parameter that takes any number of arguments is next there, one with a
name or, unless `named`, one without. -/
def atPack (named : Bool) : P Bool := do
  let toks := ((← get).toks.take 2).map (·.tok)
  let pack := toks.any fun t => t == Tok.sym "*" || t == Tok.sym "**"
  return pack && toks[1]? != some (Tok.sym ",") && (← atNamed) == named

/-- Reads the `*` or `**` before such a parameter, if it is next. -/
def fnPack : P (Option ParamKind) := do
  if ← acceptSym "*" then return some .variadic
  if ← acceptSym "**" then return some .keywords
  return none

/-- Reads the type of a parameter of a function type, as `type` does. The one of a parameter that takes any
number of arguments, `pack`, may be `*Ts`, a type for each of them (`packTy`). -/
def fnParamTy (pack : Option ParamKind) (type : P Ty) : P Ty := do
  unless ← acceptSym "*" do return ← type
  unless pack == some .variadic do fail "variadic unpacking with '*' requires a variadic argument"
  let .struct s ← type | fail "expected the name of types after `*`"
  pure (packTy s)

end MojoGrimoire.Parse
