import MojoGrimoire.Core.Types

/-!
The modules of the standard library, and the names that its packages have
(#1597).

The library is the package `std`. What a program may import from it, or reach
through it, follows the rules of any package: a package has the names of its
own file, and `from p import n` gives a name of `p`, and otherwise its module
`n`. A name that a package lacks is an error of the program, while a name that
it has and the model lacks is outside the subset. So the names are listed here
whether the model has them or not, for every package but `std.prelude`, whose
names every file has.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The modules inside each package of the library, by the package's path. -/
def packageModules : List (String × String) :=
  [("std",
    "_gpu _plugin algorithm atomic base64 benchmark bit builtin collections compile complex documentation \
     experimental ffi format hash io iter itertools logger math memory net origin os pathlib prelude pwd \
     python random reflection runtime simd stat subprocess sys tempfile testing time traits utils"),
   ("std._gpu", "host primitives"),
   ("std._gpu.host", "info"),
   ("std._gpu.primitives", "id"),
   ("std._plugin", "_impl _trait _triple_default cuda hip metal selector"),
   ("std._plugin.cuda", "cuda_cast cuda_gpu_id cuda_math cuda_plugin cuda_time"),
   ("std._plugin.hip", "hip_cast hip_gpu_id hip_hostcall hip_intrinsics hip_math hip_plugin hip_time"),
   ("std._plugin.metal", "metal_plugin"),
   ("std.algorithm", "backend functional"),
   ("std.algorithm.backend", "cpu tile unswitch vectorize"),
   ("std.algorithm.backend.cpu", "map"),
   ("std.atomic", "atomic"),
   ("std.base64", "_b64encode base64"),
   ("std.benchmark", "_progress bencher benchmark compiler memory quick_bench"),
   ("std.bit", "bit mask"),
   ("std.builtin",
    "_closure _coroutine _enum _format_float _startup _stubs anytype bool breakpoint builtin_slice \
     calling_convention comparable constrained debug_assert device_passable dtype error float_literal \
     floatable format_int globals identifiable inline_level int int_literal len none range rebind reversed \
     simd_length sort string_literal swap tuple type_aliases value variadics"),
   ("std.collections",
    "_asan_annotations _conditional _optional_argument _swisstable array binary_heap bitset check_bounds \
     counter deque dict interval linked_list list optional set span string type_dict"),
   ("std.collections.string",
    "_grapheme_break _grapheme_break_lookups _parsing_numbers _unicode _unicode_lookups _utf8 codepoint error \
     format iterators string string_span"),
   ("std.collections.string._parsing_numbers", "constants parsing_floats"),
   ("std.compile", "compile"),
   ("std.complex", "complex"),
   ("std.documentation", "documentation"),
   ("std.experimental", "net sync"),
   ("std.experimental.net", "blocking"),
   ("std.experimental.net.blocking", "tcp"),
   ("std.experimental.net.blocking.tcp", "listener option socket stream"),
   ("std.experimental.sync", "_sys mutex"),
   ("std.experimental.sync._sys", "pthread"),
   ("std.ffi", "cstring unsafe_union"),
   ("std.format", "_utils repr tstring"),
   ("std.hash", "_ahash _fnv1a hash hasher"),
   ("std.io", "_syscall error file file_descriptor io write"),
   ("std.itertools", "itertools"),
   ("std.logger", "logger"),
   ("std.math", "constants fast math polynomial uutils"),
   ("std.memory",
    "_poison address_space alloc arc_pointer maybe_uninit memory owned_pointer pointer stack_allocation unsafe"),
   ("std.net", "_socket _sys addr option"),
   ("std.net._sys", "inet linux macos socket_addr unix"),
   ("std.os", "_linux_aarch64 _linux_x86 _macos env fstat os path pathlike process"),
   ("std.os.path", "path"),
   ("std.pathlib", "path"),
   ("std.pwd", "_linux _macos pwd"),
   ("std.python", "_cpython bindings conversions numpy python python_object"),
   ("std.random", "_rng philox random"),
   ("std.reflection", "function location reflect type_info"),
   ("std.runtime", "_asyncrt"),
   ("std.stat", "stat"),
   ("std.subprocess", "subprocess"),
   ("std.sys",
    "_assembly _build _epoll _io _io_uring _kqueue _libc _libc_errno _metal_print arg compile debug defines \
     info intrinsics libc terminate"),
   ("std.sys._epoll", "aarch64 x86_64"),
   ("std.sys._kqueue", "macos"),
   ("std.sys.libc", "_futex _pthread _pthread_darwin _pthread_linux"),
   ("std.tempfile", "tempfile"),
   ("std.testing", "_ffi assert_aborts prop suite testing"),
   ("std.testing.prop", "random runner strategy"),
   ("std.testing.prop.strategy", "list_strategy simd_strategy string_strategy"),
   ("std.time", "time"),
   ("std.traits", "anytype copyable deinitable movable"),
   ("std.utils",
    "_ansi _nicheable _select _serialize _visualizers coord fast_div index lock numerics static_tuple variant")]

/-- The names that each package of the library has, by the package's path. A few
do not stand on one line, because they look like misspelled words. -/
def packageNames : List (String × String) :=
  [("std", "std"),
   ("std.algorithm",
    "BinaryTile1DTileUnitFunc Dynamic1DTileUnitFunc Dynamic1DTileUnswitchUnitFunc Static1DTileUnitFunc \
     Static1DTileUnitFuncWithFlags Static1DTileUnswitchUnitFunc Static2DTileUnitFunc SwitchedFunction \
     SwitchedFunction2 map std tile tile_and_unswitch tile_middle_unswitch_boundaries unswitch vectorize"),
   ("std.atomic", "Atomic Ordering fence std"),
   ("std.base64", "b16decode b16encode b64decode b64encode std"),
   ("std.benchmark",
    "Batch Bench BenchConfig BenchId BenchMetric Bencher BenchmarkInfo Format Mode QuickBench Report \
     ThroughputMeasure Unit black_box clobber_memory keep run std"),
   ("std.bit",
    "bit_not bit_reverse bit_width byte_swap count_leading_zeros count_trailing_zeros log2_ceil log2_floor \
     next_power_of_two pop_count prev_power_of_two rotate_bits_left rotate_bits_right std"),
   ("std.builtin", "std"),
   ("std.collections",
    "Array BinaryHeap BitSet Counter Deque Dict ImmSpan KeyElement LinkedList List MutSpan Optional \
     OptionalReg Set Span StringDict TypeDict check_bounds check_slice_bounds std"),
   ("std.compile", "CompiledFunctionInfo compile_info std"),
   ("std.complex", "ComplexFloat32 ComplexFloat64 ComplexSIMD ComplexScalar abs std"),
   ("std.documentation", "doc_hidden std"),
   ("std.experimental", "std"),
   ("std.experimental.sync", "Mutex std"),
   ("std.ffi",
    "CStringSpan CompilationTarget DEFAULT_RTLD ErrNo MAX_PATH OpaquePointer OptionalReg OwnedDLHandle \
     OwnedPointer Path Pointer RTLD ThinAllocation UnsafeUnion _DLCallable _DLHandle _Global __fn_type_is_cabi \
     _c_char_dtype _c_long_dtype _c_long_long_dtype _external_call_const _find_dylib _get_dylib_function \
     _get_global _get_global_or_null _get_kgen_string _get_max_path _null _try_find_dylib abort c_char \
     c_double c_float c_int c_long c_long_long c_pid_t c_short c_size_t c_ssize_t c_uchar c_uint c_ulong \
     c_ulong_long c_ushort dealloc default_rtld dlclose dlerror dlopen dlsym external_call get_errno \
     get_static_string is_32bit is_64bit set_errno size_of std stdPathLike unsafe_cast"),
   ("std.format",
    "ParameterList Span TypeList Writable Writer __TupleLike __Union _enum _enum_reflection_write_to \
     _enum_write_payload_elements _field_conforms_to_error _reflection_write_to _unqualified_type_name \
     call_write_repr_to call_write_to downcast reflect repr std"),
   ("std.hash",
    "DefaultComptimeHasher DefaultHashBuilder DefaultHasher Hashable Hasher HasherBuilder hash hash_bytes std"),
   ("std.io",
    "BorrowedFileDescriptor FileDescriptor FileHandle IOError IOErrorKind RawFileDescriptor Writable Writer \
     input print std"),
   ("std.iter",
    "Iterable IterableOwned Iterator StopIteration TypeList _ChainedIterator _Empty _Enumerate _FilterIterator \
     _MapIterableIterator _MapIterableOwnedIterator _MapIterator _Once _PeekableIterator _ZipIterator \
     _all_yield_same_owned _all_yield_same_owned_condition _all_yield_same_ref _all_yield_same_ref_condition \
     _iterable_owned_to_iterator _iterable_to_iterator abort chain downcast empty enumerate filter iter map \
     next once peekable std zip"),
   ("std.itertools", "count cycle drop drop_while product repeat std take take_while"),
   ("std.logger", "Level Logger std"),
   ("std.math",
    "Absable CeilDiv\
     able Ceilable DivModable Floorable Roundable Truncable abs acos acosh align_down align_up \
     asin asinh atan atan2 atanh cbrt ceil ceildiv clamp comb copysign cos cosh divmod e erf erfc exp exp2 \
     expm1 factorial floor fma frexp gamma gcd hypot inf iota isclose isfinite isinf isnan j0 j1 lcm ldexp \
     lgamma log log10 log1p log2 logb max min modf mulhi mulwide nan nextafter perm pi pow recip remainder \
     round rsqrt scalb sin sinh sqrt std tan tanh tau trunc ulp y0 y1"),
   ("std.memory",
    "AddressSpace Alignment Allocation ArcPointer ImmOpaquePointer ImmPointer Layout MaybeUninit \
     MutOpaquePointer MutPointer OpaquePointer OptionalImmPointer OptionalMutPointer OptionalPointer \
     OwnedPointer Pointer ThinAllocation alloc bitcast dealloc forget_deinit pack_bits stack_allocation std \
     unsafe_destroy_n unsafe_memcmp unsafe_memcpy unsafe_memmove unsafe_memset unsafe_memset_zero \
     unsafe_stack_allocation unsafe_uninit_copy_n unsafe_uninit_move_n"),
   ("std.net", "IpAddr Ipv4Addr Ipv6Addr SocketAddr SocketAddrV4 SocketAddrV6 std"),
   ("std.origin",
    "AnyOrigin ImmAnyOrigin ImmOrigin ImmStaticOrigin ImmUnsafeAnyOrigin ImmUnsafeUntrackedOrigin \
     ImmUntrackedOrigin ImmutAnyOrigin MutAnyOrigin MutOrigin MutUnsafeAnyOrigin MutUnsafeUntrackedOrigin \
     MutUntrackedOrigin Origin OriginSet UnsafeAnyOrigin UnsafeUntrackedOrigin UntrackedOrigin \
     _LitOriginTypeOfMut std"),
   ("std.os",
    "PathLike Pipe Process SEEK_CUR SEEK_END SEEK_SET abort chdir getenv getuid isatty link listdir lstat \
     makedirs mkdir path remove removedirs rmdir sep setenv stat stat_result std symlink unlink unsetenv"),
   ("std.pathlib", "DIR_SEPARATOR Path _dir_of_current_file cwd dir_separator std"),
   ("std.pwd", "getpwnam getpwuid std"),
   ("std.python", "ConvertibleFromPython ConvertibleToPython Python PythonObject std"),
   ("std.random",
    "NormalRandom Random rand randint randn randn_float64 random_float64 random_si64 random_ui64 seed shuffle \
     std"),
   ("std.reflection",
    "Reflected ReflectedFn SourceLocation call_location get_function_name get_linkage_name reflect reflect_fn \
     source_location std"),
   ("std.runtime", "_ensure_runtime_init external_call initialize_runtime parallelism_level std"),
   ("std.simd",
    "Array BFloat16 Byte CeilDiv\
     able Ceilable CompilationTarget ConvertibleFromPython ConvertibleToPython \
     Coord CoordLike CurrentPlugin DevicePassable DeviceTypeEncoder DivModable Endian EnumLike FPUtils \
     FastMathFlag Float16 Float32 Float4_e2m1fn Float64 Float8_e4m3fn Float8_e4m3fnuz Float8_e5m2 \
     Float8_e5m2fnuz Float8_e8m0fnu Floorable Hasher Int Int128 Int16 Int256 Int32 Int64 Int8 IntervalElement \
     MutOpaquePointer Python PythonObject SIMD SIMDLength Scalar Truncable TryCastSIMDError U8x16 UInt UInt128 \
     UInt16 UInt256 UInt32 UInt64 UInt8 _CastPluginHookFnType _FromInt _RegisterPackType \
     _calc_initial_buffer_size _calc_initial_buffer_size_int32 _calc_initial_buffer_size_int64 \
     _convert_f32_to_float8_u\
     e8m0 _convert_float8_u\
     e8m0_to_f32 _floor _has_native_f8_support _inf \
     _integral_type_of _isinf _isnan _max_finite _max_or_inf _min_finite _min_or_neg_inf _modf _modf_scalar \
     _nan _pow _powf _powf_scalar _powi _pshuf _pshuf_or_tbl1 _rotate_mask _scalar_repr_alias _shift_mask \
     _simd_apply _simd_construction_checks _simd_dtype_checks _tbl1 _uint_type_of_width \
     _unsigned_integral_type_of _write_float _write_int _write_scalar abort add_fn align_of and_fn bit_width \
     bit_width_of bitcast body byte_swap c_double c_long c_size_t c_ssize_t indices is_32bit is_gpu \
     lldb_formatter_wrapping_type llvm_intrinsic log2_floor max_fn min_fn mul_fn or_fn pack_bits pop_count \
     size_of std trunc unsafe_memcpy"),
   ("std.stat",
    "S_IFBLK S_IFCHR S_IFDIR S_IFIFO S_IFLNK S_IFMT S_IFREG S_IFSOCK S_ISBLK S_ISCHR S_ISDIR S_ISFIFO S_ISLNK \
     S_ISREG S_ISSOCK std"),
   ("std.subprocess", "run std"),
   ("std.sys",
    "CompilationTarget Endian PrefetchCache PrefetchLocality PrefetchOptions PrefetchRW _RegisterPackType \
     align_of argv bit_width_of breakpointhook codegen_unreachable compressed_store current_accelerator exit \
     gather get_defined_bool get_defined_dtype get_defined_int get_defined_string has_accelerator \
     has_amd_rdna_gpu_accelerator inlined_assembly is_amd_gpu is_apple_gpu is_defined is_gpu is_nvidia_gpu \
     llvm_intrinsic masked_load masked_store num_logical_cores num_performance_cores num_physical_cores \
     prefetch scatter simd_bit_width simd_byte_width simd_width_of size_of std stderr stdin stdout \
     strided_load strided_store"),
   ("std.tempfile", "NamedTemporaryFile TemporaryDirectory gettempdir mkdtemp std"),
   ("std.testing",
    "TestSuite _assert_aborts assert_almost_equal assert_equal assert_equal_pyobj assert_false assert_is \
     assert_is_not assert_not_equal assert_raises assert_true std"),
   ("std.testing.prop", "PropTest PropTestConfig Rng Strategy std"),
   ("std.testing.prop.strategy", "List Rng SIMD Strategy std"),
   ("std.time", "global_perf_counter_ns monotonic perf_counter perf_counter_ns sleep std time_function"),
   ("std.traits",
    "AnyType Copyable Deinitable ImplicitlyCopyable IsTriviallyCopyable IsTriviallyDeinitable \
     IsTriviallyMovable Movable is_trivially_copyable is_trivially_deinitable is_trivially_movable std"),
   ("std.utils",
    "BlockingScopedLock BlockingSpinLock Index IndexList SpinWaiter StaticTuple Variant product std")]

/-- The names of a package of the library that are not the declarations that
every file has under the same names, by the package's path. In all others the
two are the same declaration, but for `std`. The module of `std.complex` that is a
file has its `abs` too. -/
def packageOwn : List (String × String) :=
  [("std.algorithm", "map"), ("std.complex", "abs"), ("std.complex.complex", "abs"), ("std.ffi", "OpaquePointer"),
   ("std.memory", "ImmOpaquePointer MutOpaquePointer OpaquePointer alloc"), ("std.simd", "MutOpaquePointer")]

/-- The words of the entry of `path` in `table`, if it has one. -/
def packageRow (table : List (String × String)) (path : List Name) : Option (List Name) :=
  (table.lookup (".".intercalate path)).map (·.splitOn " ")

/-- Whether the library has the module at `path`. -/
def isLibraryModule (path : List Name) : Bool :=
  path == ["std"] || ((packageRow packageModules path.dropLast).getD []).contains (path.getLastD "")

/-- Whether the package of the library at `path` has the name `n`, or `none`
for a module whose names are not listed. -/
def libraryHas (path : List Name) (n : Name) : Option Bool :=
  (packageRow packageNames path).map (·.contains n)

end MojoGrimoire.Parse
