/-!
The texts of the iterators over a text that a variable holds (#1820), written
as those of the other iterators are (`MojoGrimoire.Parse.listIterSource`): `P` is
the type of the text that is left, a view or a `StaticString`.
-/

namespace MojoGrimoire.Parse

/-- What the text that is left loses with `part`, its last part when `back` holds
and its first one otherwise: the bounds of the slice that remains. -/
def leftOver (back : Bool) : String :=
  if back then "byte=0:self.rest.byte_length() - part.byte_length()"
  else "byte=part.byte_length():self.rest.byte_length()"

/-- The struct of an iterator over a text, whose rounds take the part named `part`
off the text that is left, at its end when `back` holds. They give the part, or
its value when `values` holds. -/
def textIterSource (part : String) (values back : Bool) : String :=
  let given := if values then "self.rest._firstcodepoints()" else "part"
  s!"
struct Walk:
    var rest: P

    def __init__(out self, rest: P):
        self.rest = rest

    def __next__(mut self) raises Stop -> K:
        if self.rest.byte_length() == 0:
            STOP
        var part = self.rest._first{part}()
        var given = {given}
        self.rest = self.rest[{leftOver back}]
        return given
"

/-- The method `name` that takes a part and gives an `Optional`. An iterator that
goes backwards does so in its rounds only: `next()` takes the first part that is
left and `next_back()` the last one, whichever way the rounds go. -/
def optionalTextSource (name part : String) (values back : Bool) : String :=
  let given := if values then "self.rest._firstcodepoints()" else "part"
  s!"
struct Walk:
    def {name}(mut self) -> Maybe:
        if self.rest.byte_length() == 0:
            return Maybe(None)
        var part = self.rest._first{part}()
        var given = {given}
        self.rest = self.rest[{leftOver back}]
        return Maybe(given)
"

/-- How many parts named `part` are left. -/
def countedTextSource (part : String) : String := s!"
struct Walk:
    def __len__(self) -> Int:
        return self.rest._count{part}()
"

/-- What looks at the next part and leaves it. -/
def peekedTextSource : String := "
struct Walk:
    def peek_next(self) -> Maybe:
        var walk = self.copy()
        return walk.next()
"

/-- What looks at the last part and leaves it. -/
def peekedBackSource : String := "
struct Walk:
    def peek_back(mut self) -> Maybe:
        var walk = self.copy()
        return walk.next_back()
"

/-- What gives the grapheme clusters of a text, each with the number of the byte
where it starts. -/
def textIndicesSource : String := "
struct Walk:
    var rest: P
    var at: Int

    def __init__(out self, rest: P):
        self.rest = rest
        self.at = 0

    def __next__(mut self) raises Stop -> K:
        if self.rest.byte_length() == 0:
            STOP
        var part = self.rest._firstgraphemes()
        self.rest = self.rest[byte=part.byte_length():self.rest.byte_length()]
        self.at += part.byte_length()
        return (self.at - part.byte_length(), part)
"

/-- What gives the bytes of a text. -/
def textBytesSource : String := "
struct Walk:
    var rest: P
    var at: Int

    def __init__(out self, rest: P):
        self.rest = rest
        self.at = 0

    def __len__(self) -> Int:
        return self.rest.byte_length() - self.at

    def __next__(mut self) raises Stop -> K:
        if self.at >= self.rest.byte_length():
            STOP
        self.at += 1
        return self.rest.as_bytes()[self.at - 1]
"

/-- The kinds of iterators over a text, each with the method that makes one. -/
def textIterKinds : List (String × String) :=
  [("codepoint_slices", "_CodepointSliceIter"), ("codepoint_slices_reversed", "_ReversedCodepointSliceIter"),
   ("graphemes", "_GraphemeSliceIter"), ("graphemes_reversed", "_ReversedGraphemeSliceIter"),
   ("codepoints", "_CodepointsIter"), ("bytes", "_BytesIter"), ("grapheme_indices", "_GraphemeIndicesIter")]

/-- The texts of the struct of the iterators that the method `m` of a text makes. -/
def textIterSources (m : String) : List String :=
  let ends (part : String) :=
    [countedTextSource m, optionalTextSource "next" part false false,
      optionalTextSource "next_back" (part ++ "_reversed") false true, peekedBackSource]
  match m with
  | "codepoint_slices" => [textIterSource m false false, peekedTextSource] ++ ends m
  | "codepoint_slices_reversed" => [textIterSource m false true, peekedTextSource] ++ ends "codepoint_slices"
  | "graphemes" => textIterSource m false false :: ends m
  | "graphemes_reversed" => textIterSource m false true :: ends "graphemes"
  | "codepoints" =>
    [textIterSource "codepoint_slices" true false, countedTextSource m,
      optionalTextSource "next" "codepoint_slices" true false, peekedTextSource]
  | "bytes" => [textBytesSource]
  | "grapheme_indices" => [textIndicesSource]
  | _ => []

end MojoGrimoire.Parse
