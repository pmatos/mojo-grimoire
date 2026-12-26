import MojoGrimoire.Core.Types

/-!
The types of the views of a text (#1820).

`StringSpan[o]` is a view of the content of a `String`, as `Span[T, o]` is
one of the elements of a list (#1225), and follows its rules. It is the type
of such a view, of elements of a type that no program can write. Its value is
the text that it shows: whatever changes the content that it was taken from
makes the view invalid, so the text cannot change under it.

`StaticString` is a view of what never dies, a literal. It holds no
reference to a place of the program, so it is a struct like any other, whose
one hidden field is the text.
-/

namespace MojoGrimoire.Core

/-- The type `StringSpan` of the views of a text. -/
def textSpan : Ty := .listIter (.struct "$text") (.view .reading)

/-- Whether `t` is the type of the views of a text. -/
def isTextSpan : Ty → Bool
  | .listIter (.struct "$text") (.view _) => true
  | _ => false

/-- Whether `t` is the type of a view of a text that names its origin, as the elements of a list are. -/
def isHeldText (t : Ty) : Bool := t matches .listIter (.struct "$text") (.held ..)

/-- The type of a view of elements of type `t`, once it is read from one whose type
names its origin: a view of a text only reads. -/
def heldViewTy (t : Ty) : Ty := if t == .struct "$text" then textSpan else .listIter t (.view .inferred)

/-- The type `t` with each view whose origin is left open as one with no origin
in its type. A view keeps what its type says that it may do to its elements. -/
def plainViews : Ty → Ty
  | .listIter t (.held k .open) => match heldViewTy t, k with
    | .listIter t (.view .inferred), .changing => .listIter t (.view .changing)
    | .listIter t (.view .inferred), .reading => .listIter t (.view .reading)
    | t, _ => t
  | .list t => .list (plainViews t)
  | .array t n => .array (plainViews t) n
  | t => t

/-- The name of the struct that `StaticString` is, which no program can
write. -/
def staticName : Name := "StaticString[]"

/-- The type `StaticString`. -/
def staticText : Ty := .struct staticName

/-- The field of a `StaticString` that holds its text. -/
def staticField : Name := "$text"

/-- The name of the struct that `Codepoint` is, which no program can write. -/
def codepointName : Name := "Codepoint[]"

/-- The type `Codepoint`, a number that Unicode gives a character. -/
def codepointTy : Ty := .struct codepointName

/-- The name of the struct that `NoneType` is (#1907), which no program can write. -/
def noneTypeName : Name := "NoneType[]"

/-- The type `NoneType`, to which `None` converts. -/
def noneTy : Ty := .struct noneTypeName

/-- The type of the views of the bytes of a text, `Span[UInt8, _]`. -/
def byteSpan : Ty := .listIter (.num (.int .uint8)) (.view .inferred)

end MojoGrimoire.Core
