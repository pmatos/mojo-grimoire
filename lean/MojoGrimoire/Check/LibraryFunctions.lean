import MojoGrimoire.Core.Program

/-!
The functions of the library that a file has to import, by the number of their
declarations (#1597).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The functions that the library declares once. -/
def singleFunctions : List Name :=
  ["Index", "S_ISBLK", "S_ISCHR", "S_ISDIR", "S_ISFIFO", "S_ISLNK", "S_ISREG", "S_ISSOCK",
   "align_down", "align_up", "argv", "assert_almost_equal", "assert_false", "assert_not_equal",
   "assert_true", "basename", "bit_not", "bit_reverse", "bit_width", "bitcast", "byte_swap",
   "ceil", "chdir", "clamp", "clobber_memory", "comb", "copysign", "cos", "count",
   "count_leading_zeros", "count_trailing_zeros", "cwd", "dealloc", "dirname", "exists",
   "expanduser", "expandvars", "external_call", "factorial", "fence", "floor", "fma",
   "forget_deinit", "frexp", "get_defined_bool", "get_errno", "getenv", "getsize", "gettempdir",
   "global_perf_counter_ns", "has_accelerator", "inlined_assembly", "is_32bit", "is_64bit",
   "is_absolute", "is_amd_gpu", "is_apple_gpu", "is_defined", "is_gpu", "is_nvidia_gpu",
   "isatty", "isclose", "isdir", "isfile", "isfinite", "isinf", "islink", "isnan", "join",
   "keep", "ldexp", "lexists", "link", "listdir", "llvm_intrinsic", "log", "log2_ceil",
   "log2_floor", "lstat", "makedirs", "mkdir", "mkdtemp", "modf", "monotonic",
   "next_power_of_two", "normpath", "pack_bits", "perf_counter", "perf_counter_ns", "perm",
   "pop_count", "prefetch", "prev_power_of_two", "realpath", "remainder", "remove",
   "removedirs", "repeat", "rmdir", "rotate_bits_left", "rotate_bits_right", "run", "set_errno",
   "setenv", "simd_bit_width", "simd_byte_width", "sin", "split", "split_extension",
   "splitroot", "sqrt", "stat", "symlink", "trunc", "unlink", "unsafe_alloc",
   "unsafe_destroy_n", "unsafe_memcmp", "unsafe_memcpy", "unsafe_memmove", "unsafe_memset",
   "unsafe_uninit_copy_n", "unsafe_uninit_move_n", "unsetenv"]

/-- The functions that the library declares several times, so that the name alone
says not which of them it is. -/
def severalFunctions : List Name :=
  ["align_of", "assert_equal", "assert_raises", "bit_width_of", "black_box", "ceildiv", "cycle",
   "drop", "drop_while", "exit", "exp", "gcd", "get_defined_int", "lcm", "product",
   "simd_width_of", "size_of", "sleep", "stack_allocation", "take", "take_while",
   "unsafe_memset_zero", "unsafe_stack_allocation", "vectorize"]

/-- Whether the program imports `x`, which is a function that the library declares
once. -/
def importsSingle (prog : Program) (x : Name) : Bool := prog.imported.contains x && singleFunctions.contains x

/-- Whether the program imports `x`, which the library declares several times. -/
def importsSeveral (prog : Program) (x : Name) : Bool := prog.imported.contains x && severalFunctions.contains x

end MojoGrimoire.Check
