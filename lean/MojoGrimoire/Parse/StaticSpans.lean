import MojoGrimoire.Parse.Import

/-!
The long name of `StaticString` (#1822).

`StringSpan[ImmStaticOrigin]` is the type `StaticString`: a view of a text that no variable holds. A program may
write either name wherever it writes a type or calls one, so the long one is read as the short one.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The tokens `toks` with `StaticString` in the place of `StringSpan[ImmStaticOrigin]`, and of the same with the old name
`StringSlice`. A program that gives one of these names a meaning of its own keeps its tokens. -/
def staticSpans (toks : List Token) : List Token :=
  if ["StringSpan", "StringSlice", "StaticString", "ImmStaticOrigin"].any (bindsName · toks) then toks else go toks
where
  /-- Reads the tokens from the first to the last. -/
  go : List Token → List Token
    | [] => []
    | t :: ts =>
      if (t.tok == .ident "StringSpan" || t.tok == .ident "StringSlice") &&
          (ts.take 3).map (·.tok) == [.sym "[", .ident "ImmStaticOrigin", .sym "]"] then
        { t with tok := .ident "StaticString" } :: go (ts.drop 3)
      else t :: go ts
  termination_by ts => ts.length

end MojoGrimoire.Parse
