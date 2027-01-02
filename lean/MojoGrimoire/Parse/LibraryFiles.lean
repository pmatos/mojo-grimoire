import MojoGrimoire.Core.Types

/-!
The names that each module of the standard library passes on (#2079).

A name can be imported from the module that declares it, and from any module
whose own file imports it. So the module of `sort` is `std.builtin.sort`, and
`std.os.os` has `List`. The tables list the names whether the model has them or
not, so that a name which the model learns can be imported from every module
that has it. The names were tried one by one with the compiler
(`tests/sweep/library-names/README.md`, point 1); those for Python and for other
devices are left out.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The names of the modules of the library that are files, by the path of the
module. -/
def libraryFiles : List (String × String) :=
  [("std.atomic.atomic", "Atomic Ordering abort bitcast fence"),
   ("std.base64.base64", "b16decode b16encode b64decode b64encode"),
   ("std.bit.bit",
    "bit_not bit_reverse bit_width bit_width_of byte_swap count_leading_zeros count_trailing_zeros \
     is_negative llvm_intrinsic log2_ceil log2_floor next_power_of_two pop_count prev_power_of_two \
     rotate_bits_left rotate_bits_right select"),
   ("std.bit.mask", "bit_width_of is_negative splat"),
   ("std.builtin.anytype", "Some SomeTypeList"),
   ("std.builtin.bool", "Bool Boolable EnumLike Hasher Set all any c_long select"),
   ("std.builtin.breakpoint", "breakpoint breakpointhook"),
   ("std.builtin.builtin_slice", "ContiguousSlice FormatStruct Named Slice StridedSlice slice"),
   ("std.builtin.calling_convention", "CallingConvention"),
   ("std.builtin.comparable", "Comparable EnumLike Equatable ParameterList TypeList abort reflect"),
   ("std.builtin.constrained", "get_static_string reflect"),
   ("std.builtin.debug_assert",
    "ASSERT_MODE SourceLocation abort assume call_location debug_assert get_defined_string \
     is_debug_build is_gpu"),
   ("std.builtin.device_passable",
    "Array CompilationTarget MutOpaquePointer OpaquePointer StaticTuple reflect size_of"),
   ("std.builtin.dtype", "DType Hasher abort bit_width_of"),
   ("std.builtin.error",
    "ArcPointer CStringSpan Error FormatStruct OwnedPointer StackTrace c_char external_call is_gpu"),
   ("std.builtin.float_literal", "FloatLiteral"),
   ("std.builtin.floatable", "Floatable FloatableRaising"),
   ("std.builtin.format_int", "bin bit_width_of hex oct"),
   ("std.builtin.globals", "global_constant is_trivially_copyable is_trivially_deinitable"),
   ("std.builtin.identifiable", "Identifiable"),
   ("std.builtin.inline_level", "InlineLevel"),
   ("std.builtin.int", "Indexer Intable IntableRaising index"),
   ("std.builtin.int_literal", "Ceilable Floorable IntLiteral Truncable"),
   ("std.builtin.len", "Sized SizedRaising len"),
   ("std.builtin.none", "NoneType"),
   ("std.builtin.range", "ceil ceildiv fma range select size_of unlikely"),
   ("std.builtin.rebind", "downcast rebind rebind_var"),
   ("std.builtin.reversed", "Deque Hasher HasherBuilder ReversibleRange Span reversed"),
   ("std.builtin.simd_length", "SIMDLength abort select"),
   ("std.builtin.sort",
    "Layout Span alloc bit_width_of ceil count_leading_zeros dealloc insertion_sort_threshold partition \
     sort"),
   ("std.builtin.string_literal",
    "CStringSpan CodepointSliceIter CodepointsIter GraphemeSliceIter PathLike StaticString \
     StringLiteral c_char"),
   ("std.builtin.swap", "swap"),
   ("std.builtin.tuple",
    "FormatStruct Hasher MaybeUninit NicheIndex NicheStorageTraits Tuple TypeList TypeNames \
     UnsafeCustomNicheStorage UnsafeNicheable downcast is_trivially_copyable is_trivially_deinitable \
     is_trivially_movable write_sequence_to"),
   ("std.builtin.type_aliases", "EllipsisType Never"),
   ("std.builtin.value", "Defaultable RegisterPassable TrivialRegisterPassable materialize"),
   ("std.builtin.variadics",
    "FormatStruct ParameterList TypeList TypeNames VariadicList VariadicPack downcast global_constant"),
   ("std.collections.array",
    "Array ContiguousSlice Hasher MaybeUninit MutOpaquePointer align_down check_bounds \
     check_slice_bounds downcast forget_deinit is_trivially_copyable is_trivially_deinitable \
     is_trivially_movable max min reflect size_of unsafe_destroy_n unsafe_uninit_copy_n \
     unsafe_uninit_move_n"),
   ("std.collections.binary_heap", "BinaryHeap"),
   ("std.collections.bitset",
    "Array BitSet FormatStruct align_down bit_width_of ceildiv check_bounds log2_floor pack_bits \
     pop_count simd_width_of unsafe_memcpy unsafe_memset_zero vectorize"),
   ("std.collections.check_bounds",
    "ContiguousSlice SourceLocation call_location check_bounds check_slice_bounds is_gpu"),
   ("std.collections.counter",
    "CountTuple Counter DefaultHashBuilder DefaultHasher Dict Hasher HasherBuilder Variant"),
   ("std.collections.deque",
    "Deque Hasher Layout ThinAllocation alloc check_bounds dealloc downcast drop next_power_of_two"),
   ("std.collections.dict",
    "DefaultComptimeHasher DefaultHashBuilder DefaultHasher Dict DictEntry DictKeyError EmptyDictError \
     Hasher HasherBuilder KeyElement Layout StringDict SwissTable SwissTableEntry alloc ctrl_deleted \
     dealloc downcast h2 initial_capacity is_occupied unsafe_memset"),
   ("std.collections.linked_list",
    "Hasher Layout LinkedList Node ThinAllocation alloc call_location check_bounds dealloc downcast"),
   ("std.collections.list",
    "Allocation ContiguousSlice Hasher Layout List Optional Pointer StridedSlice ThinAllocation abort \
     alloc check_bounds check_slice_bounds dealloc downcast reflect size_of unsafe_memcpy \
     unsafe_uninit_move_n"),
   ("std.collections.optional",
    "EmptyOptionalError EnumLike FormatStruct Hasher MaybeUninit MutOpaquePointer NicheIndex Optional \
     OptionalReg ParameterList TypeList TypeNames UnsafeCustomNicheStorage UnsafeNicheable Variant \
     abort align_of call_location downcast forget_deinit rebind rebind_var reflect size_of \
     write_repr_to write_to"),
   ("std.collections.set",
    "DefaultHashBuilder DefaultHasher Dict DictEntry FormatStruct Hasher HasherBuilder KeyElement Named \
     Set TypeNames downcast write_sequence_to"),
   ("std.collections.span",
    "ContiguousSlice Hasher ImmSpan MaybeUninit MutOpaquePointer MutSpan NicheIndex Span \
     UnsafeNicheable check_bounds check_slice_bounds downcast is_trivially_copyable \
     is_trivially_deinitable is_trivially_movable reflect simd_width_of splat unsafe_destroy_n \
     unsafe_memcpy unsafe_uninit_copy_n vectorize"),
   ("std.collections.string.codepoint", "Codepoint count_leading_zeros likely splat"),
   ("std.collections.string.error", "UTF8Error"),
   ("std.collections.string.format", "Variant get_static_string global_constant"),
   ("std.collections.string.iterators",
    "BytesIter CodepointSliceIter CodepointsIter GraphemeIndicesIter GraphemeSliceIter gbp_prepend"),
   ("std.collections.string.string",
    "Atomic BytesIter CStringSpan CodepointSliceIter CodepointsIter ContiguousSlice GraphemeIndicesIter \
     GraphemeSliceIter Hasher KeyElement Layout MaybeUninit NicheIndex Ordering PathLike Span String \
     TString ThinAllocation UTF8Chunks UTF8Error UnsafeNicheable abort alloc ascii atof atol \
     bit_width_of c_char call_location check_slice_bounds chr count_leading_zeros dealloc fence \
     flushing_write_buffer_bytes global_constant is_32bit ord size_of unsafe_memcmp unsafe_memcpy \
     unsafe_memset"),
   ("std.collections.string.string_span",
    "BytesIter CStringSpan CodepointSliceIter CodepointsIter ContiguousSlice GraphemeIndicesIter \
     GraphemeSliceIter Hasher PathLike Span StaticString StringSpan UTF8Error abort align_down c_char \
     call_location check_bounds check_slice_bounds count_trailing_zeros get_static_string is_lowercase \
     is_uppercase likely pack_bits simd_width_of splat to_lowercase to_uppercase unlikely unsafe_memcmp"),
   ("std.collections.type_dict", "TypeDict"),
   ("std.complex.complex",
    "ComplexFloat32 ComplexFloat64 ComplexSIMD ComplexScalar FormatStruct llvm_intrinsic"),
   ("std.documentation.documentation", "doc_hidden"),
   ("std.experimental.sync.mutex", "LockGuard Mutex pthread"),
   ("std.ffi.cstring", "CStringSpan MaybeUninit NicheIndex UnsafeNicheable c_char size_of"),
   ("std.ffi.unsafe_union",
    "FormatStruct Named TypeNames UnsafeUnion align_of is_trivially_copyable is_trivially_deinitable \
     is_trivially_movable size_of"),
   ("std.format.repr", "repr"),
   ("std.format.tstring", "StaticTuple TString abort global_constant write_to"),
   ("std.hash.hash",
    "DefaultHasher EnumLike Hashable Hasher ParameterList TypeList abort hash hash_bytes reflect"),
   ("std.hash.hasher",
    "AHasher DefaultComptimeHasher DefaultHashBuilder DefaultHasher Fnv1a Hasher HasherBuilder"),
   ("std.io.error", "ErrNo Hasher IOError IOErrorKind SocketAddr UTF8Error get_errno"),
   ("std.io.file",
    "FileDescriptor FileHandle IOError O_APPEND O_CLOEXEC O_CREAT O_RDONLY O_RDWR O_TRUNC O_WRONLY \
     RawFileDescriptor SEEK_END SEEK_SET Span abort c_int c_ssize_t cap_io_length dirname external_call \
     makedirs open platform_map size_of stdPathLike"),
   ("std.io.file_descriptor",
    "BorrowedFileDescriptor CompilationTarget FcntlCommands FileDescriptor IOError MaybeUninit \
     RawFileDescriptor Span UnsafeSingleNicheable abort c_int c_ssize_t cap_io_length check \
     external_call fcntl is_gpu libc_close"),
   ("std.io.io",
    "BorrowedFileDescriptor BufferMode CStringSpan CompilationTarget FilePtr RawFileDescriptor c_char \
     c_int c_size_t c_ssize_t dup external_call fclose fdopen fflush get_static_string input is_gpu \
     libc libc_close print setvbuf stdin stdout unsafe_cast"),
   ("std.itertools.itertools", "count cycle drop drop_while forget_deinit product repeat take take_while"),
   ("std.logger.logger",
    "Color DEFAULT_LEVEL Level Logger SourceLocation Text abort call_location default_level \
     get_defined_string"),
   ("std.math.constants", "e log2e pi tau"),
   ("std.math.fast", "exp_approx_f32"),
   ("std.math.math",
    "Absable CeilDivable Ceilable CompilationTarget ComplexSIMD DivModable FPUtils FastDiv Floorable \
     Roundable Span StaticTuple Truncable abort abs acos acosh align_down align_up asin asinh atan \
     atan2 atanh bit_width_of bitcast cbrt ceil ceildiv clamp comb copysign cos cosh \
     count_leading_zeros count_trailing_zeros divmod erf erfc exp exp2 exp_approx_f32 expm1 factorial \
     floor fma frexp gamma gcd hypot inf iota is_32bit is_gpu isclose isfinite isinf isnan j0 j1 lcm \
     ldexp lgamma llvm_intrinsic log log10 log1p log2 log2e logb max min modf mulhi mulwide nan \
     nextafter perm pi polynomial_evaluate pow recip remainder round rsqrt scalb simd_width_of sin sinh \
     size_of sqrt tan tanh trunc ulp vectorize y0 y1"),
   ("std.math.polynomial", "polynomial_evaluate"),
   ("std.math.uutils",
    "align_down align_up ualign_down ualign_up uceildiv udivmod udivmod_unchecked ufloordiv umod"),
   ("std.memory.address_space", "AddressSpace EnumLike"),
   ("std.memory.alloc",
    "Alignment Allocation FormatStruct Layout ManagedAllocation MaybeUninit Named NicheIndex \
     ThinAllocation UnsafeNicheable abort align_of alloc dealloc is_trivially_deinitable size_of \
     unlikely unsafe_alloc"),
   ("std.memory.arc_pointer",
    "Allocation ArcPointer Atomic FormatStruct Hasher Layout MaybeUninit Ordering Repr ThinAllocation \
     TypeNames WeakPointer alloc dealloc fence"),
   ("std.memory.maybe_uninit",
    "MaybeUninit is_trivially_copyable is_trivially_deinitable is_trivially_movable unsafe_memset_zero"),
   ("std.memory.memory",
    "Endian Layout align_of alloc byte_swap codegen_unreachable dealloc external_call forget_deinit \
     get_defined_string iota is_gpu is_trivially_copyable is_trivially_deinitable is_trivially_movable \
     libc llvm_intrinsic simd_byte_width simd_width_of size_of unsafe_destroy_n unsafe_memcmp \
     unsafe_memcpy unsafe_memmove unsafe_memset unsafe_memset_zero unsafe_uninit_copy_n \
     unsafe_uninit_move_n vectorize"),
   ("std.memory.owned_pointer",
    "Allocation FormatStruct Layout MutOpaquePointer OwnedPointer Repr ThinAllocation TypeNames alloc \
     dealloc"),
   ("std.memory.pointer",
    "AddressSpace CompilationTarget FormatStruct ImmOpaquePointer ImmPointer MaybeUninit \
     MutOpaquePointer MutPointer Named NicheStorageTraits OpaquePointer OptionalReg Pointer TypeNames \
     UnsafeCustomNicheStorage UnsafeSingleNicheable abort align_of bit_width_of call_location gather \
     is_gpu is_nvidia_gpu is_trivially_deinitable is_trivially_movable pointer_to_int reflect scatter \
     size_of strided_load strided_store unsafe_cast unsafe_memcpy"),
   ("std.memory.stack_allocation", "align_of is_gpu stack_allocation unsafe_stack_allocation"),
   ("std.memory.unsafe", "SIMDLength bit_width_of bitcast is_amd_gpu is_nvidia_gpu pack_bits"),
   ("std.net.addr", "Hasher IpAddr Ipv4Addr Ipv6Addr SocketAddr SocketAddrV4 SocketAddrV6"),
   ("std.net.option", "IOError c_int"),
   ("std.os.env", "c_int external_call getenv setenv unsetenv"),
   ("std.os.fstat", "CompilationTarget IOError lstat stat stat_result std PathLike"),
   ("std.os.os",
    "Array CompilationTarget IOError List OpaquePointer RawFileDescriptor SEEK_CUR SEEK_END SEEK_SET \
     SourceLocation TString abort block_idx c_char c_int call_location chdir exists external_call \
     getuid is_apple_gpu is_gpu isatty isdir link listdir makedirs mkdir remove removedirs rmdir sep \
     split stdPathLike symlink thread_idx unlink"),
   ("std.os.path.path",
    "CompilationTarget MAX_PATH S_ISDIR S_ISLNK S_ISREG basename c_char dirname exists expanduser \
     expandvars get_errno getenv getpwnam getpwuid getsize getuid is_absolute isdir isfile islink join \
     lexists libc_realpath normpath realpath sep split split_extension splitroot stat stdPathLike"),
   ("std.os.pathlike", "PathLike"),
   ("std.os.process",
    "CStringSpan CompilationTarget FcntlCommands FcntlFDFlags List Optional Pipe Process ProcessStatus \
     SignalCodes WaitFlags c_char c_int c_pid_t close fcntl get_errno kill pipe posix_spawnp sep \
     waitpid"),
   ("std.pathlib.path",
    "CompilationTarget IOError Path PathLike c_char call_location cwd dir_separator external_call \
     listdir stat_result"),
   ("std.pwd.pwd", "CompilationTarget Passwd getpwnam getpwuid"),
   ("std.random.philox", "Endian NormalRandom Random bitcast cos fma log mulwide pi sin sqrt"),
   ("std.random.random",
    "floor perf_counter_ns rand randint randn randn_float64 random_float64 random_si64 random_ui64 seed \
     shuffle"),
   ("std.reflection.function", "CompilationTarget ReflectedFn reflect_fn"),
   ("std.reflection.location",
    "MaybeUninit SourceLocation UnsafeSingleNicheable call_location reflect source_location"),
   ("std.reflection.reflect", "CompilationTarget ParameterList Reflected TypeList downcast reflect"),
   ("std.reflection.type_info",
    "CompilationTarget get_function_name get_linkage_name get_static_string reflect"),
   ("std.simd",
    "Array BFloat16 Byte Ceilable CompilationTarget Coord CoordLike DivModable Endian \
     EnumLike FPUtils FastMathFlag Float16 Float32 Float4_e2m1fn Float64 Float8_e4m3fn Float8_e4m3fnuz \
     Float8_e5m2 Float8_e5m2fnuz Float8_e8m0fnu Floorable Hasher Int Int128 Int16 Int256 Int32 Int64 \
     Int8 IntervalElement MutOpaquePointer SIMD SIMDLength Scalar Truncable TryCastSIMDError UInt \
     UInt128 UInt16 UInt256 UInt32 UInt64 UInt8 abort align_of bit_width bit_width_of bitcast byte_swap \
     c_double c_long c_size_t c_ssize_t is_32bit is_gpu llvm_intrinsic log2_floor pack_bits pop_count \
     size_of trunc unsafe_memcpy"),
   ("std.stat.stat",
    "S_IFBLK S_IFCHR S_IFDIR S_IFIFO S_IFLNK S_IFMT S_IFREG S_IFSOCK S_ISBLK S_ISCHR S_ISDIR S_ISFIFO \
     S_ISLNK S_ISREG S_ISSOCK"),
   ("std.subprocess.subprocess", "FilePtr Span c_char external_call libc pclose popen run unsafe_cast"),
   ("std.sys.arg", "argv external_call"),
   ("std.sys.compile",
    "codegen_unreachable debug_level get_defined_int get_defined_string is_defined optimization_level \
     sanitize_address"),
   ("std.sys.debug", "breakpointhook"),
   ("std.sys.defines",
    "MojoVersion get_defined_bool get_defined_dtype get_defined_int get_defined_string is_defined \
     mojo_version"),
   ("std.sys.info",
    "CompilationTarget Endian PluginHooks StdPlugin TargetPluginSelector align_of bit_width_of \
     current_accelerator downcast external_call has_accelerator is_32bit is_64bit is_amd_gpu \
     is_apple_gpu is_apple_m5 is_apple_m6 is_gpu is_nvidia_gpu num_logical_cores num_performance_cores \
     num_physical_cores platform_map platform_type_map simd_bit_width simd_byte_width simd_width_of \
     size_of stdlib_plugin"),
   ("std.sys.intrinsics",
    "PrefetchCache PrefetchLocality PrefetchOptions PrefetchRW assume compressed_store expect gather \
     is_gpu likely llvm_intrinsic masked_load masked_store prefetch scatter size_of strided_load \
     strided_store unlikely"),
   ("std.sys.terminate", "c_int exit libc"),
   ("std.tempfile.tempfile",
    "NamedTemporaryFile Path Span TMP_MAX TemporaryDirectory gettempdir mkdtemp random_ui64"),
   ("std.testing.assert_aborts",
    "CompilationTarget NamedTemporaryFile PR_SET_DUMPABLE Process RLIMIT_CORE SourceLocation abort argv \
     c_int c_pid_t call_location dup2 fork get_errno getenv perf_counter prctl remove rlimit \
     sanitize_address setenv setrlimit sleep stderr stdout unsetenv"),
   ("std.testing.prop.random", "Rng random_ui64"),
   ("std.testing.prop.runner", "PropTest PropTestConfig Rng Strategy _PropTestError perf_counter_ns"),
   ("std.testing.prop.strategy.list_strategy", "List Rng SIMD Strategy _ListStrategy"),
   ("std.testing.prop.strategy.simd_strategy", "Rng Strategy _SIMDStrategy"),
   ("std.testing.prop.strategy.string_strategy", "Rng Strategy _CodepointStrategy _StringStrategy"),
   ("std.testing.suite",
    "Set SourceLocation TestReport TestResult TestSuite TestSuiteReport Text argv call_location \
     get_function_name perf_counter_ns sep"),
   ("std.testing.testing",
    "AssertRaises AssertRaisesWithCheckedError AssertRaisesWithMessage AssertRaisesWithType Color \
     SourceLocation Text assert_almost_equal assert_equal assert_equal_pyobj assert_false assert_is \
     assert_is_not assert_not_equal assert_raises assert_true call_location isclose"),
   ("std.time.time",
    "CompilationTarget ceil external_call floor global_perf_counter_ns is_gpu monotonic perf_counter \
     perf_counter_ns sleep time_function"),
   ("std.traits.anytype", "AnyType"),
   ("std.traits.copyable", "Copyable ImplicitlyCopyable Movable downcast is_trivially_copyable"),
   ("std.traits.deinitable", "Deinitable deinit downcast is_trivially_deinitable"),
   ("std.traits.movable", "Movable downcast is_trivially_movable"),
   ("std.utils.index", "Hasher Index IndexList MutOpaquePointer StaticTuple bit_width_of product"),
   ("std.utils.lock",
    "Atomic BlockingScopedLock BlockingSpinLock Ordering SpinWaiter c_size_t external_call"),
   ("std.utils.numerics",
    "CompilationTarget FPUtils FlushDenormals bitcast get_accum_type inf inlined_assembly isfinite \
     isinf isnan llvm_intrinsic max_finite max_or_inf min_finite min_or_neg_inf nan neg_inf nextafter"),
   ("std.utils.static_tuple",
    "MutOpaquePointer StaticTuple downcast is_trivially_copyable is_trivially_deinitable \
     is_trivially_movable reflect"),
   ("std.utils.variant",
    "FormatStruct Hasher MaybeUninit NicheIndex TypeNames UnsafeCustomNicheStorage UnsafeNicheable \
     Variant abort align_of call_location downcast is_trivially_copyable is_trivially_deinitable \
     is_trivially_movable size_of")]

end MojoGrimoire.Parse
