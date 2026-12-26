import MojoGrimoire.Parse.Library

/-!
The type `NoneType` of the library (#1907): a struct with no fields, whose values
are written `None`. The literal `None` has a type of its own, as what a function without a
result gives has, and converts to `NoneType`. Nothing converts back.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The declaration of `NoneType`, where `Nothing` stands for the type of `None`. -/
def noneSource : String := "
struct NoneType(Defaultable, ImplicitlyCopyable, TrivialRegisterPassable, Writable):
    @implicit
    def __init__(out self, value: Nothing):
        pass

    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"None\")

    def write_repr_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"None\")
"

/-- The struct that `NoneType` is, under its name `s`. A function of the name, so that only a
program that uses the type reads the text. -/
def noneDecl (s : Name) : Option StructDecl := fromSource [("NoneType", .struct s), ("Nothing", .noneType)] [] noneSource

end MojoGrimoire.Parse
