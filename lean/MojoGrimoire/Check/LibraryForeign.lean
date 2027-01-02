import MojoGrimoire.Check.State

/-!
The C functions that the library's own functions call (#2086), with the kinds
of what they pass and take. A program that calls one of them too passes and
takes the same kinds (`MojoGrimoire.Check.checkForeign`,
`tests/sweep/c-calls/README.md`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What `isatty` calls. -/
def terminalCall : InstEvent := .foreign "isatty" [.half] [.half]

/-- What a descriptor calls to write. -/
def sendingCall : InstEvent := .foreign "write" [.half, .address, .word] [.word]

/-- What the library calls to write a line, or the message with which it ends a
run. -/
def writingCalls : List InstEvent := [
  sendingCall, .foreign "close" [.half] [.half],
  .foreign "dup" [.half] [.half], .foreign "fdopen" [.half, .address] [.word],
  .foreign "fflush" [.word] [.half], .foreign "fclose" [.word] [.half]]

/-- What it calls when the system refuses something: `strerror` gives the text of
the error. -/
def refusalCalls : List InstEvent := .foreign "strerror" [.half] [.address] :: writingCalls

/-- What the library's function behind the callee `f` calls. -/
def libraryCalls (f : Name) : List InstEvent :=
  let state (g : String) : InstEvent := .foreign g [.half, .address, .address] [.half]
  let made : InstEvent := .foreign "mkdir" [.address, .word] [.half]
  match f with
  | "$system$getenv" => .foreign "getenv" [.address] [.word] :: writingCalls
  | "$system$setenv" => .foreign "setenv" [.address, .address, .half] [.half] :: writingCalls
  | "$system$sleep" | "$system$sleep whole" => [.foreign "nanosleep" [.address, .word] [.half]]
  | "$system$perf_counter_ns" | "$system$perf_counter" | "$system$monotonic" | "$system$global_perf_counter_ns" =>
    [.foreign "clock_gettime" [.half, .address] [.half]]
  | "$workingDirectory" => .foreign "getcwd" [.address, .word] [.word] :: writingCalls
  | "$inputLine" => .foreign "getdelim" [.address, .address, .half, .word] [.word] :: writingCalls
  | "$fileOpen" =>
    [.foreign "open" [.address, .half, .rest] [.half], state "__xstat", state "__lxstat", made] ++ refusalCalls
  | "$fileRead" | "$fileReadBytes" => .foreign "read" [.half, .address, .word] [.word] :: refusalCalls
  | "$fileSeek" => .foreign "lseek" [.half, .word, .word] [.word] :: refusalCalls
  | "$fileWrite" | "$descriptorClose" => refusalCalls
  | "$fileSend" | "$descriptorText" => [sendingCall]
  | "$descriptorRefused" => writingCalls
  | "$fileClose" => [.foreign "close" [.half] [.half]]
  | "$pipeMake" => [.foreign "pipe" [.address] [.half], .foreign "fcntl" [.half, .half, .rest] [.half]]
  | "$fileIsTerminal" => [terminalCall]
  | "$numberIsTerminal" => terminalCall :: writingCalls
  | "$descriptorEnter" => [.foreign "fchdir" [.half] [.half]]
  | "$descriptorCopy" => .foreign "fcntl" [.half, .half, .rest] [.half] :: refusalCalls
  | "$fileRemove" => .foreign "unlink" [.address] [.half] :: refusalCalls
  | "$directoryMake" => made :: refusalCalls
  | "$directoryRemove" => .foreign "rmdir" [.address] [.half] :: refusalCalls
  | "$directoryNames" =>
    [.foreign "opendir" [.address] [.word], .foreign "readdir" [.address] [.word],
      .foreign "closedir" [.address] [.half]] ++ refusalCalls
  | "$fileSize" | "$pathIsThere" | "$pathIsFile" | "$pathIsDirectory" => state "__xstat" :: refusalCalls
  | "$libraryOpen" => [.foreign "dlopen" [.word, .half] [.word], .foreign "dlerror" [] [.word]]
  | "$libraryHas" | "$librarySymbol" => [.foreign "dlsym" [.word, .address] [.word]]
  | "$libraryClose" => [.foreign "dlclose" [.word] [.half]]
  | _ => []

end MojoGrimoire.Check
