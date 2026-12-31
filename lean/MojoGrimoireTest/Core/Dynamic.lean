import MojoGrimoire.Core.Dynamic

/-!
Tests of `MojoGrimoire.Core.Dynamic` (#2506). The rule is checked by the probes of
`tests/sweep/dynamic-libraries/`; these are the cases that tell its parts apart.
-/

namespace MojoGrimoireTest.Core.Dynamic

open MojoGrimoire.Core

-- The math library needs the C library, and not the other way round.
#guard Library.math.has? "strlen" == some true
#guard Library.math.has? "floor" == some true
#guard Library.c.has? "floor" == some false
#guard Library.c.has? "" == some false

-- `atexit` belongs to the program, and `cfree` is kept only for old programs.
#guard Library.c.has? "atexit" == some false
#guard Library.program.has? "cfree" == some false

-- What Mojo's own library has is not known, but for a few names.
#guard Library.program.has? "KGEN_CompilerRT_AlignedAlloc" == some true
#guard Library.program.has? "KGEN_CompilerRT_x" == none

-- 0 names the program, and no other number that is not given names a library.
#guard Library.ofNumber? 0 == some .program
#guard [Library.program, .math, .c].all fun l => Library.ofNumber? l.number == some l
#guard Library.ofNumber? 9 == none

private def header (class_ machine : UInt8) : ByteArray :=
  ⟨#[0x7f, 0x45, 0x4c, 0x46, class_, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, machine, 0, 1, 0, 0, 0] ++ Array.replicate 40 0⟩

private def start : MojoGrimoire.Core.System :=
  { files := #[(["a"], "hello".toUTF8), (["d", "t.so"], header 1 62), (["e", "t.so"], header 2 3), (["f", "t.so"], header 2 62)],
    directories := [["d"], ["e"], ["f"]], environment := [("LD_LIBRARY_PATH", "d:e")] }

private def fails (path : String) (flags : Int) (reason : String) : Bool :=
  start.openLibrary path flags == .failed s!"dlopen failed: {reason}"

#guard start.openLibrary "libm.so.6" 258 == .opened .math
#guard start.openLibrary "libc.so.6\x00x" 1 == .opened .c
#guard start.openLibrary "" 2 == .opened .program

-- The flags are checked before the path, and only their lowest 32 bits count.
#guard fails "nosuch" 1024 "invalid mode parameter"
#guard fails "nosuch" 256 "nosuch: invalid mode for dlopen(): Invalid argument"
#guard start.openLibrary "libc.so.6" (2 ^ 32 + 1) == .opened .c

-- A name with no `/` is no file of the working directory.
#guard fails "a" 1 "a: cannot open shared object file: No such file or directory"
#guard fails "./a" 1 "./a: file too short"
#guard fails "./a/b" 1 "./a/b: cannot open shared object file: Not a directory"
#guard fails "./d" 1 "./d: cannot read file data: Is a directory"

-- A library for another machine is passed over where the names are looked for, and not where a path leads.
#guard fails "t.so" 1 "t.so: wrong ELF class: ELFCLASS32"
#guard fails "e/t.so" 1 "e/t.so: cannot open shared object file: No such file or directory"

-- The user's own libraries are outside the subset.
#guard start.openLibrary "f/t.so" 1 matches .outside _

end MojoGrimoireTest.Core.Dynamic
