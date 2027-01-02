import MojoGrimoire.Check.DynamicCalls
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
  | "$fileWrite" | "$fileWriteString" | "$descriptorText" => some (readingSig [.int, .string] .noneType)
  | "$fileWriteBytes" | "$fileWriteAll" | "$fileSend" => some (readingSig [.int, .list (.num (.int .uint8))] .noneType)
  | "$fileClose" | "$descriptorClose" | "$descriptorEnter" => some (readingSig [.int] .noneType)
  | "$fileIsTerminal" | "$numberIsTerminal" => some (readingSig [.int] .bool)
  | "$descriptorCopy" => some (readingSig [.int] .int)
  | "$descriptorRefused" => some (readingSig [] .noneType)
  | "$pipeMake" => some (readingSig [.bool, .bool] (.list .int))
  | "$fileRemove" | "$directoryRemove" | "$parentsRemove" | "$directoryChange" | "$treeRemove" =>
    some (readingSig [.string] .noneType)
  | "$directoryMake" => some (readingSig [.string, .int] .noneType)
  | "$directoriesMake" => some (readingSig [.string, .int, .bool] .noneType)
  | "$linkMake" | "$nameAdd" => some (readingSig [.string, .string] .noneType)
  | "$fileStatus" => some (readingSig [.string, .string, .bool] (.list .int))
  | "$pathReal" => some (readingSig [.string] .string)
  | "$temporaryName" => some (readingSig [] .string)
  | "$directoryNames" => some (readingSig [.string] (.list .string))
  | "$fileSize" => some (readingSig [.string] .int)
  | "$pathIsThere" | "$pathIsFile" | "$pathIsDirectory" | "$pathIsLink" => some (readingSig [.string] .bool)
  | "$errorCode" => some (readingSig [.string] .int)
  | "$pathJoin" | "$errorShown" => some (readingSig [.string, .string] .string)
  | "$pathName" | "$pathHead" | "$pathSuffix" | "$pathRepr" | "$inputLine"
  | "$pathNormal" | "$pathRoot" | "$pathRest" | "$pathStem" | "$pathExtension" | "$pathVariables" | "$pathUser" => some (readingSig [.string] .string)
  | "$workingDirectory" => some (readingSig [] .string)
  | "$outside" => some (readingSig [.string] .noneType)
  | "$randomSeed" => some (readingSig [.int] .noneType)
  | "$randomWord" => some (readingSig [] (.num (.int .uint64)))
  | "$philoxWord" => some (readingSig [.num (.int .uint64), .num (.int .uint64), .num (.int .uint64), .int, .int]
      (.num (.int .uint32)))
  | "$arguments" => some (readingSig [] (.list .string))
  | _ => if f.startsWith "$library" then dynamicSig f else foreignSig f

end MojoGrimoire.Check
