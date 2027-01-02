import MojoGrimoire.Core.SymbolsC
import MojoGrimoire.Core.SymbolsCRest
import MojoGrimoire.Core.SymbolsMath
import MojoGrimoire.Core.SystemFiles

/-!
Shared libraries that a program opens while it runs (#2506): how one is found
by its name, the reason when it does not open, and the names in it. The rule is in
`tests/sweep/dynamic-libraries/README.md`.

Two libraries are always there, the C library and the math library, and both
belong to every program. What other libraries a system has is not known, so
what depends on that is outside the subset.
-/

namespace MojoGrimoire.Core

/-- What a program can open: itself, with every library that belongs to it, or
one of its two C libraries. -/
inductive Library where
  | program
  | math
  | c
  deriving DecidableEq, Repr

/-- The word by which C names an open library. The program is also found by 0. -/
def Library.number : Library → Nat
  | .program => 1
  | .math => 2
  | .c => 3

/-- The open library that the word `n` names, if it names one. -/
def Library.ofNumber? (n : Int) : Option Library :=
  if n == 0 then some .program else [Library.program, .math, .c].find? (·.number == n)

/-! # The names in a library -/

/-- Whether `x` is one of the words of `text`, which spaces separate. -/
def isWordOf (text x : String) : Bool := !x.isEmpty && (text.splitOn " ").contains x

/-- How the names start that Mojo's own run-time library, those of C++ and the
loader may have. -/
def runtimeStarts : List String :=
  ["__", "_Z", "_dl_", "_rtld", "_r_debug", "_Unwind", "KGEN", "XXH", "MLog", "ZSTD", "ZDICT", "lzma", "LLVM", "llvm", "gz", "get_crc_table", "deflate", "inflate",
   "crc32", "adler32", "compress", "uncompress", "TCMalloc", "Tcmalloc", "Absl", "zlib", "zError", "atomic_flag"]

/-- Whether a program finds the name `x` in the library `l`, or in those that `l`
needs, if that is known. The math library needs the C library. -/
def Library.has? (l : Library) (x : String) : Option Bool :=
  if isWordOf firstNamesOfC x || isWordOf restNamesOfC x then some true
  else match l with
    | .c => some false
    | .math => some (isWordOf namesOfMath x)
    | .program =>
      if isWordOf namesOfMath x || ["KGEN_CompilerRT_AlignedAlloc", "_Znwm"].contains x then some true
      else if runtimeStarts.any (x.startsWith ·) then none
      else some false

/-- The text `s` up to its first zero byte, as C takes it. -/
def uptoZero (s : String) : String := (s.takeWhile (· != '\x00')).toString

/-! # Opening one -/

/-- Further libraries that a system may have for every program, by their names. -/
def systemLibraries : List String :=
  ["libc.so", "libm.so", "libdl.so", "libdl.so.2", "libpthread.so", "libpthread.so.0", "librt.so", "librt.so.1",
   "libutil.so", "libutil.so.1", "libanl.so", "libanl.so.1", "libresolv.so", "libresolv.so.2", "libnsl.so",
   "libnsl.so.1", "libmvec.so", "libmvec.so.1", "libcrypt.so", "libcrypt.so.1", "libcrypt.so.2", "libthread_db.so",
   "libthread_db.so.1", "libBrokenLocale.so.1", "libgcc_s.so", "libgcc_s.so.1", "libstdc++.so", "libstdc++.so.6",
   "libatomic.so", "libatomic.so.1", "libgmp.so", "libgmp.so.10", "libz.so", "libz.so.1", "ld-linux-x86-64.so.2",
   "linux-vdso.so.1"]

/-- How the names start of the libraries that Mojo has. -/
def runtimeLibraries : List String := ["libKGEN", "libAsyncRT", "libMSupport", "libLLVM", "libMGPRT", "libmof", "libNVPTX"]

/-- Why there is no file to open, for the error of the system with the number `n`. -/
def noLibrary (n : Nat) : String := s!"cannot open shared object file: {errorMessage n}"

/-- Why a library for 32 bits does not open, and one for another machine. -/
def otherClass : String := "wrong ELF class: ELFCLASS32"
@[inherit_doc otherClass] def otherMachine : String := noLibrary FileError.noSuchFile.number

/-- Why a file does not open as a library that starts with the bytes `header` and
has `size` bytes, or nothing if its header is one of a library of this system. -/
def headerFault? (size : Nat) (header : ByteArray) : Option String :=
  let byte (i : Nat) : Nat := (header.data[i]?.getD 0).toNat
  let word (i n : Nat) : Nat := (List.range n).foldr (fun k sum => sum * 256 + byte (i + k)) 0
  if size < 64 then some "file too short"
  else if word 0 4 != 0x464c457f then some "invalid ELF header"
  else if byte 4 != 2 then some otherClass
  else if byte 5 != 1 then some "ELF file data encoding not little-endian"
  else if byte 6 != 1 then some "ELF file version ident does not match current one"
  else if byte 7 != 0 && byte 7 != 3 then some "ELF file OS ABI invalid"
  -- Which versions the system knows is not recorded.
  else if byte 8 != 0 then none
  else if (List.range 7).any fun k => byte (9 + k) != 0 then some "nonzero padding in e_ident"
  else if word 20 4 != 1 then some "ELF file version does not match current one"
  else if word 18 2 != 62 then some otherMachine
  else if word 16 2 != 2 && word 16 2 != 3 then some "only ET_DYN and ET_EXEC can be loaded"
  else none

/-- What an opening gives: the library, the reason why there is none, or
nothing where the answer depends on what the model does not know. -/
inductive Opening where
  | opened (l : Library)
  | failed (reason : String)
  | outside (what : String)
  deriving DecidableEq, Repr

/-- The most bytes that the system takes in one name, and in a path. -/
def longestName : Nat := 255
@[inherit_doc longestName] def longestPath : Nat := 4095

/-- What the path `path` leads to for the system, which takes no name and no path that is
too long: `none` stands for that error. -/
def System.leads (s : System) (path : String) : Answer (Option Entry) := do
  if path.utf8ByteSize > longestPath then return none
  let names := path.splitOn "/"
  match names.findIdx? (·.utf8ByteSize > longestName) with
  | some i =>
    -- What is before the long name is followed first.
    let before := "/".intercalate (names.take i) ++ "/."
    let _ ← s.resolve (if i == 0 then "." else before)
    return none
  | none =>
    let found := s.entry (← s.resolve path)
    match found with
    | .missing | .link _ => .failed .noSuchFile
    | .file _ | .device _ => if path.endsWith "/" then .failed .notADirectory else return some found
    | .directory => return some found

/-- Why the file at `path` does not open as a library. -/
def System.openAsLibrary (s : System) (path : String) : Opening :=
  match s.leads path with
  | .failed e => .failed (noLibrary e.number)
  | .outside what => .outside what
  -- The error of a name that is too long.
  | .done none => .failed (noLibrary 36)
  | .done (some .directory) => .failed s!"cannot read file data: {errorMessage FileError.isADirectory.number}"
  | .done (some found) =>
    let bytes := match found with
      | .file i => s.contents (.file i)
      | .device t => s.contents t
      | _ => .empty
    match headerFault? bytes.size (bytes.extract 0 64) with
    | some why => .failed why
    | none => .outside "a shared library of the user's own"

/-- The directories that `LD_LIBRARY_PATH` lists, as the start of the path of a file in each. -/
def System.libraryStarts (s : System) : List String :=
  if s.libraryPath.isEmpty then [] else
  (s.libraryPath.splitToList fun c => c == ':' || c == ';').map fun d =>
    if d.isEmpty then "" else (d.dropEndWhile (· == '/')).toString ++ "/"

/-- The first library `x` in the directories `starts` of `LD_LIBRARY_PATH`, or the error of
the file there, each with its path. One for another machine is passed over. `other` says whether one for
32 bits was. -/
def System.searchLibrary (s : System) (x : String) : (other : Bool) → List String → Option (String × Opening)
  | other, [] => if other then some (x, .failed otherClass) else none
  | other, d :: ds =>
    let path := d ++ x
    match s.leads path with
    | .failed _ | .done none => s.searchLibrary x other ds
    | _ =>
      let found := s.openAsLibrary path
      if found == .failed otherClass then s.searchLibrary x true ds
      else if found == .failed otherMachine then s.searchLibrary x other ds
      else some (path, found)

/-- The path `path` with `names` for the parts `$ORIGIN`, `$LIB` and `$PLATFORM` of it, which may
stand in `{}`, and whether it has one. -/
def withoutTokens (name : String) (path : String) : String × Bool :=
  match path.splitOn "$" with
  | [] | [_] => (path, false)
  | first :: rest =>
    let parts := rest.map fun part =>
      let found := ["ORIGIN", "LIB", "PLATFORM"].findSome? fun x =>
        if part.startsWith ("{" ++ x ++ "}") then some (part.drop (x.length + 2)).toString
        else if part.startsWith x then
          let after := (part.drop x.length).toString
          if after.front.isAlphanum && !after.isEmpty || after.startsWith "_" then none else some after
        else none
      (found.elim ("$" ++ part) (name ++ ·), found.isSome)
    (first ++ String.join (parts.map (·.1)), parts.any (·.2))

/-- Opens the file at `path`, in which `$LIB` and its like stand for a directory of
the system's: one that is not here, unless a name that it may have is. -/
def System.openFileAsLibrary (s : System) (path : String) : Opening :=
  if !(withoutTokens "" path).2 then s.openAsLibrary path else
  let here := path.startsWith "$" ||
    ["lib", "lib64", "lib/x86_64-linux-gnu", "x86_64", "haswell", "xeon_phi"].any fun x =>
      !(s.leads (withoutTokens x path).1 matches .failed _)
  if here then .outside "a directory of the system's in the path of a library"
  else .failed (noLibrary FileError.noSuchFile.number)

/-- `dlopen(path, flags)`: the library, or the whole text of the error. -/
def System.openLibrary (s : System) (path : String) (flags : Int) : Opening :=
  let path := uptoZero path
  let mode := (flags % 2 ^ 32).toNat
  let failed (path why : String) : Opening :=
    .failed s!"dlopen failed: {path}{if path.isEmpty then "" else ": "}{why}"
  let settled : String × Opening → Opening
    | (path, .failed why) => failed path why
    | (_, r) => r
  if mode &&& 0x110f != mode then failed "" "invalid mode parameter"
  else if mode &&& 3 == 0 then failed path s!"invalid mode for dlopen(): {errorMessage FileError.invalidArgument.number}"
  else if path.isEmpty then .opened .program
  else if path.contains '/' then settled (path, s.openFileAsLibrary path)
  else if path == "libc.so.6" then .opened .c
  else if path == "libm.so.6" then .opened .math
  else if s.libraryPath.contains '$' then .outside "a directory of the system's in `LD_LIBRARY_PATH`"
  else if let some found := s.searchLibrary path false s.libraryStarts then settled found
  else if path == "." || path == ".." then
    failed ("/usr/lib/" ++ path) s!"cannot read file data: {errorMessage FileError.isADirectory.number}"
  else if systemLibraries.contains path || runtimeLibraries.any (path.startsWith ·) then .outside "a library that only some systems have"
  else failed path (noLibrary (if path.utf8ByteSize > longestName then 36 else FileError.noSuchFile.number))

end MojoGrimoire.Core
