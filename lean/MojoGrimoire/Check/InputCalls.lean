import MojoGrimoire.Check.ForeignTexts
import MojoGrimoire.Check.HashCalls

/-!
The calls on what surrounds a run (#1821), which no program can write: only
the texts of the library's functions do. A file is given by the number of its
descriptor.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The signature of the callee `f` when it is a call on what surrounds the
run, or on a text for C (#2086). -/
def inputSig (f : Name) : Option Signature :=
  match f with
  | "$fileOpen" => some (readingSig [.string, .string] .int)
  | "$fileRead" => some (readingSig [.int, .int, .string] .string)
  | "$fileReadBytes" => some (readingSig [.int, .int, .string] (.list (.num (.int .uint8))))
  | "$fileSeek" => some (readingSig [.int, .int, .num (.int .uint8)] (.num (.int .uint64)))
  | "$fileWrite" => some (readingSig [.int, .string] .noneType)
  | "$fileClose" => some (readingSig [.int] .noneType)
  | "$fileRemove" | "$directoryMake" | "$directoryRemove" | "$parentsRemove" => some (readingSig [.string] .noneType)
  | "$directoriesMake" => some (readingSig [.string, .bool] .noneType)
  | "$directoryNames" => some (readingSig [.string] (.list .string))
  | "$fileSize" => some (readingSig [.string] .int)
  | "$pathIsFile" | "$pathIsDirectory" => some (readingSig [.string] .bool)
  | "$pathJoin" => some (readingSig [.string, .string] .string)
  | "$pathName" | "$pathHead" | "$pathSuffix" | "$pathRepr" | "$inputLine" => some (readingSig [.string] .string)
  | "$workingDirectory" => some (readingSig [] .string)
  | "$arguments" => some (readingSig [] (.list .string))
  | _ => foreignSig f

end MojoGrimoire.Check
