import MojoGrimoire.Parse.Lexer

/-!
The constants of files (#2509): how C opens one, in `std.io.file`, and the kinds of files
in the number `st_mode`, in `std.stat`. The values are those of Linux. The rules are in
`tests/sweep/file-constants/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The constants of `std.io.file`. The ways to open a file are literals, and the others are of the type `Int`. -/
def openConstants : List (Name × List Tok) :=
  let int (n : Nat) : List Tok := [.ident "Int", .sym "(", .int n, .sym ")"]
  [("O_RDONLY", [.int 0]), ("O_WRONLY", [.int 1]), ("O_RDWR", [.int 2]), ("O_CREAT", int 0x40),
   ("O_TRUNC", int 0x200), ("O_APPEND", int 0x400), ("O_CLOEXEC", int 0x80000)]

/-- The constants of `std.stat`, which are literals: `S_IFMT` covers the bits that say the kind of a
file, and each of the others is one kind. -/
def kindConstants : List (Name × List Tok) :=
  [("S_IFMT", 0xF000), ("S_IFSOCK", 0xC000), ("S_IFLNK", 0xA000), ("S_IFREG", 0x8000), ("S_IFBLK", 0x6000),
   ("S_IFDIR", 0x4000), ("S_IFCHR", 0x2000), ("S_IFIFO", 0x1000)].map fun (x, n) => (x, [.int n])

end MojoGrimoire.Parse
