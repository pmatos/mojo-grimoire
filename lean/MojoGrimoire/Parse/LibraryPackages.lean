import MojoGrimoire.Parse.LibraryFiles
import MojoGrimoire.Parse.LibraryNames

/-!
The names that each module of the standard library has, from three tables: that
of the packages (`packageNames`), that of the modules that are files
(`libraryFiles`), and the modules and inner packages that these two leave out
(#2079). The tables hold names that the model lacks too.
-/

namespace MojoGrimoire.Parse

/-- The names of the modules and inner packages of the library that neither
`packageNames` nor `libraryFiles` has, by path. -/
def otherModules : List (String × String) :=
  [("std.collections.interval",
    "Deque Interval IntervalElement IntervalTree Layout ThinAllocation abort alloc dealloc"),
   ("std.collections.string",
    "BytesIter Codepoint CodepointsIter GraphemeSliceIter StaticString String StringSpan UTF8Error \
     ascii atof atol chr ord"),
   ("std.os.path",
    "basename dirname exists expanduser expandvars getsize is_absolute isdir isfile islink join lexists \
     normpath path realpath split split_extension splitroot"),
   ("std.testing.prop", "PropTest PropTestConfig Rng Strategy"),
   ("std.testing.prop.random", "Rng random_ui64 seed_fn"),
   ("std.testing.prop.runner", "PropTest PropTestConfig Rng Strategy perf_counter_ns"),
   ("std.testing.prop.strategy", "List Rng SIMD Strategy"),
   ("std.testing.prop.strategy.list_strategy", "List Rng SIMD Strategy"),
   ("std.testing.prop.strategy.simd_strategy", "Rng Strategy"),
   ("std.testing.prop.strategy.string_strategy", "Rng Strategy"),
   ("std.utils.coord",
    "Array ComptimeInt Coord CoordLike DynamicCoord Idx IndexList MutOpaquePointer StaticCoord abort \
     coord coord_to_index_list crd2idx dyn_coord idx2crd reflect ufloordiv umod"),
   ("std.utils.fast_div", "FastDiv bit_width_of log2_ceil mulhi")]

/-- The names that the modules of the library have, by the path of the module. -/
def libraryTable : List (String × String) := packageNames ++ libraryFiles ++ otherModules

/-- Whether the module `m` of the library has the name `x`, which the model may
lack. -/
def inLibraryModule (m : String) (x : Core.Name) : Bool :=
  libraryTable.any fun (n, xs) => n == m && (xs.splitOn " ").contains x

end MojoGrimoire.Parse
