import MojoGrimoire.Core.Types

/-!
The names that each package of the standard library has (#2079), and those of
the modules that `libraryFiles` leaves out. A name that is only a module of the
package is not listed. The tables hold names that the model lacks too, as
`libraryFiles` does.
-/

namespace MojoGrimoire.Parse

/-- The names of the packages of the library, by the path of the package. -/
def libraryPackages : List (String × String) :=
  [("std.atomic", "Atomic Ordering fence"),
   ("std.base64", "b16decode b16encode b64decode b64encode"),
   ("std.bit",
    "bit_not bit_reverse bit_width byte_swap count_leading_zeros count_trailing_zeros log2_ceil \
     log2_floor next_power_of_two pop_count prev_power_of_two rotate_bits_left rotate_bits_right"),
   ("std.collections",
    "Array BinaryHeap BitSet Counter Deque Dict ImmSpan KeyElement LinkedList List MutSpan Optional \
     OptionalReg Set Span StringDict TypeDict check_bounds check_slice_bounds"),
   ("std.collections.interval",
    "Deque Interval IntervalElement IntervalTree Layout ThinAllocation abort alloc dealloc"),
   ("std.collections.string",
    "BytesIter Codepoint CodepointsIter GraphemeSliceIter StaticString String StringSpan UTF8Error \
     ascii atof atol chr ord"),
   ("std.complex", "ComplexFloat32 ComplexFloat64 ComplexSIMD ComplexScalar"),
   ("std.documentation", "doc_hidden"),
   ("std.ffi",
    "CStringSpan CompilationTarget ErrNo MAX_PATH OpaquePointer OptionalReg OwnedDLHandle OwnedPointer \
     Path Pointer RTLD ThinAllocation UnsafeUnion abort c_char c_double c_float c_int c_long \
     c_long_long c_pid_t c_short c_size_t c_ssize_t c_uchar c_uint c_ulong c_ulong_long c_ushort \
     dealloc default_rtld dlclose dlerror dlopen dlsym external_call get_errno get_static_string \
     is_32bit is_64bit set_errno size_of stdPathLike unsafe_cast"),
   ("std.format", "ParameterList Span TypeList Writable Writer downcast reflect repr"),
   ("std.hash",
    "DefaultComptimeHasher DefaultHashBuilder DefaultHasher Hashable Hasher HasherBuilder hash \
     hash_bytes"),
   ("std.io",
    "BorrowedFileDescriptor FileDescriptor FileHandle IOError IOErrorKind RawFileDescriptor Writable \
     Writer input print"),
   ("std.iter",
    "Iterable IterableOwned Iterator StopIteration TypeList abort chain downcast empty enumerate filter \
     iter map next once peekable zip"),
   ("std.itertools", "count cycle drop drop_while product repeat take take_while"),
   ("std.logger", "Level Logger"),
   ("std.math",
    "Absable Ceilable DivModable Floorable Roundable Truncable abs acos acosh align_down \
     align_up asin asinh atan atan2 atanh cbrt ceil ceildiv clamp comb copysign cos cosh divmod e erf \
     erfc exp exp2 expm1 factorial floor fma frexp gamma gcd hypot inf iota isclose isfinite isinf \
     isnan j0 j1 lcm ldexp lgamma log log10 log1p log2 logb max min modf mulhi mulwide nan nextafter \
     perm pi pow recip remainder round rsqrt scalb sin sinh sqrt tan tanh tau trunc ulp y0 y1"),
   ("std.memory",
    "AddressSpace Alignment Allocation ArcPointer ImmOpaquePointer ImmPointer Layout MaybeUninit \
     MutOpaquePointer MutPointer OpaquePointer OwnedPointer Pointer ThinAllocation alloc bitcast \
     dealloc forget_deinit pack_bits stack_allocation unsafe_destroy_n unsafe_memcmp unsafe_memcpy \
     unsafe_memmove unsafe_memset unsafe_memset_zero unsafe_stack_allocation unsafe_uninit_copy_n \
     unsafe_uninit_move_n"),
   ("std.origin",
    "AnyOrigin ImmAnyOrigin ImmOrigin ImmStaticOrigin ImmUnsafeAnyOrigin ImmUnsafeUntrackedOrigin \
     ImmUntrackedOrigin MutAnyOrigin MutOrigin MutUnsafeAnyOrigin MutUnsafeUntrackedOrigin \
     MutUntrackedOrigin Origin OriginSet UnsafeAnyOrigin UnsafeUntrackedOrigin UntrackedOrigin"),
   ("std.os",
    "PathLike Pipe Process SEEK_CUR SEEK_END SEEK_SET abort chdir getenv getuid isatty link listdir \
     lstat makedirs mkdir path remove removedirs rmdir sep setenv stat stat_result symlink unlink \
     unsetenv"),
   ("std.os.path",
    "basename dirname exists expanduser expandvars getsize is_absolute isdir isfile islink join lexists \
     normpath path realpath split split_extension splitroot"),
   ("std.pathlib", "Path cwd dir_separator"),
   ("std.pwd", "getpwnam getpwuid"),
   ("std.random",
    "NormalRandom Random rand randint randn randn_float64 random_float64 random_si64 random_ui64 seed \
     shuffle"),
   ("std.reflection",
    "Reflected ReflectedFn SourceLocation call_location get_function_name get_linkage_name reflect \
     reflect_fn source_location"),
   ("std.stat",
    "S_IFBLK S_IFCHR S_IFDIR S_IFIFO S_IFLNK S_IFMT S_IFREG S_IFSOCK S_ISBLK S_ISCHR S_ISDIR S_ISFIFO \
     S_ISLNK S_ISREG S_ISSOCK"),
   ("std.subprocess", "run"),
   ("std.sys",
    "CompilationTarget Endian PrefetchCache PrefetchLocality PrefetchOptions PrefetchRW align_of argv \
     bit_width_of breakpointhook codegen_unreachable compressed_store current_accelerator exit gather \
     get_defined_bool get_defined_dtype get_defined_int get_defined_string has_accelerator \
     inlined_assembly is_amd_gpu is_apple_gpu is_defined is_gpu is_nvidia_gpu llvm_intrinsic \
     masked_load masked_store num_logical_cores num_performance_cores num_physical_cores prefetch \
     scatter simd_bit_width simd_byte_width simd_width_of size_of stderr stdin stdout strided_load \
     strided_store"),
   ("std.tempfile", "NamedTemporaryFile TemporaryDirectory gettempdir mkdtemp"),
   ("std.testing",
    "TestSuite assert_almost_equal assert_equal assert_equal_pyobj assert_false assert_is assert_is_not \
     assert_not_equal assert_raises assert_true"),
   ("std.testing.prop", "PropTest PropTestConfig Rng Strategy"),
   ("std.testing.prop.random", "Rng random_ui64 seed_fn"),
   ("std.testing.prop.runner", "PropTest PropTestConfig Rng Strategy perf_counter_ns"),
   ("std.testing.prop.strategy", "List Rng SIMD Strategy"),
   ("std.testing.prop.strategy.list_strategy", "List Rng SIMD Strategy"),
   ("std.testing.prop.strategy.simd_strategy", "Rng Strategy"),
   ("std.testing.prop.strategy.string_strategy", "Rng Strategy"),
   ("std.time", "global_perf_counter_ns monotonic perf_counter perf_counter_ns sleep time_function"),
   ("std.traits",
    "AnyType Copyable Deinitable ImplicitlyCopyable Movable is_trivially_copyable \
     is_trivially_deinitable is_trivially_movable"),
   ("std.utils",
    "BlockingScopedLock BlockingSpinLock Index IndexList SpinWaiter StaticTuple Variant product"),
   ("std.utils.coord",
    "Array ComptimeInt Coord CoordLike DynamicCoord Idx IndexList MutOpaquePointer StaticCoord abort \
     coord coord_to_index_list crd2idx dyn_coord idx2crd reflect ufloordiv umod"),
   ("std.utils.fast_div", "FastDiv bit_width_of log2_ceil mulhi")]

end MojoGrimoire.Parse
