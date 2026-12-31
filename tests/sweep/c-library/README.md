# Feature: common functions of the C library

A feature of the rule loop (#2086)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what
the functions of the C library do that public Mojo programs call, beyond those
that the Lojok checker needs ([c-functions](../c-functions/README.md)). How a
program calls them is in [c-calls](../c-calls/README.md), and the texts that
they take are in [c-texts](../c-texts/README.md).

They are the functions of the C standard and of POSIX as Linux with 64-bit
words has them. Where the standard leaves a choice, the rule says what this
library does. `text` is an address where bytes stand that end with a zero
byte. *Nothing* as a result is the address 0, which a program can take as an
`Int`, or as `None` with a result of the type `Optional[Pointer[…]]`
(`result_optional_ptr`).

## Rule

**Results.** A program names the type of the result. One of a pointer, of a
text for C, and of an `Optional` of either works for each function that gives
an address, an `Optional[Pointer[NoneType, …]]` too (`malloc_opaque`,
`fopen_opaque`). A struct or a tuple of two numbers takes what `div` gives
(`div`, `ldiv`, `div_as_tuple`).

**Texts.**

1. `strlen(text)` counts the bytes before the zero byte, and
   `strnlen(text, n)` at most `n` of them (`strlen`, `strnlen`).
2. `strcmp(a, b)`, `strncmp(a, b, n)`, `strcasecmp(a, b)` and
   `memcmp(a, b, n)` compare bytes as numbers from 0 to 255. The first three
   stop at a zero byte that both have, those with `n` after `n` bytes, and
   `strcasecmp` takes capital ASCII letters for small ones.
   - They give 0 when they find no difference, and else a number with the
     sign of the first difference. **Only the sign is part of the rule**
     (`signs`): the library gives the difference of the two bytes
     (`pairs_at_run_time`, `memcmp_long`), and the compiler puts in 1 or -1
     where it computes the call itself, as it does for two literals when it
     optimizes, and not at `-O0`.
3. `strcpy(to, text)`, `strcat(to, text)` and `strncat(to, text, n)` write
   the bytes with a zero byte after them, the last two after the text that is
   at `to`. `strncpy(to, text, n)` writes exactly `n` bytes: zero bytes fill
   what the text leaves, and none stands at the end when the text has `n` or
   more. `memcpy`, `memmove` and `memset(to, byte, n)` write `n` bytes, also of memory
   with no value yet, whatever its type (`fm_*`; the model stops for an `Array` there), and
   `memmove` may overlap. All give `to`; `stpcpy` gives where its zero byte
   stands.
4. `strchr(text, c)` and `strrchr(text, c)` give where the byte `c % 256`
   stands first or last, and the zero byte counts. `memchr(at, c, n)`,
   `strstr(text, part)`, `strpbrk(text, set)` and `memmem` search too. Each
   gives nothing when it finds none. `strspn(text, set)` and
   `strcspn(text, set)` count the bytes at the start that are in the set, or
   are not.
5. `strdup(text)` and `strndup(text, n)` give new memory with a copy, which
   `free` gives back.
6. `strtok(text, set)` gives the next word between bytes of `set`, and writes
   a zero byte after it. With 0 for `text` it goes on where it stopped
   (`strtok_words`).
7. **Characters.** `isalpha(c)` and the others give 0 or a number that is not
   0, for `c` from -1 to 255. The numbers are those of the library's table:
   `isupper` 256, `islower` 512, `isalpha` 1024, `isdigit` 1 (from the
   compiler) or 2048, `isxdigit` 4096, `isspace` 8192, `isprint` 16384,
   `isalnum` 8, `ispunct` 4 (`ctype`, `ctype2`, `ctype3`). Only ASCII counts.
   `tolower` and `toupper` give a byte from -128 to -2 as itself plus 256.

**Memory.**

8. `malloc(n)` gives the address of `n` new bytes, a multiple of 16, and it
   is not nothing for 0 either. `calloc(k, n)` gives `k * n` zero bytes.
   `realloc(p, n)` gives memory with the bytes of `p`, as many as fit, and
   gives `p` back; `realloc(0, n)` is `malloc(n)`. `aligned_alloc(a, n)`
   gives a multiple of `a`, and `posix_memalign(to, a, n)` stores one at `to`
   and gives 0, or gives 22 when `a` is no power of two of 8 or more.
   - What cannot be had, 2^62 bytes, gives nothing and sets `errno` to 12.
   - `free(p)` gives memory back, and does nothing for 0. A program must not
     read what it gave back, or read what it never wrote.
   - The memory holds whatever a program writes there with a pointer: a
     number, a struct (`malloc_records`), a `String` (`malloc_text`). The
     pointer has an origin that no variable owns. So it keeps nothing alive,
     and a struct that frees its memory at its end may end before a pointer
     read from it is used (`malloc_owner` reads through a method).

**Numbers from text.**

9. `strtol(text, end, base)` and `strtoll` read what `strtoull` does
   (c-functions, point 1), and give the lowest or highest `Int` for a number
   out of range. `strtoul` is `strtoull`.
   - A number out of range sets `errno` to 34. A base that is none sets it to
     22 and stores nothing (`strtol_bad_base`).
   - `atol(text)` and `atoll(text)` are `strtol(text, 0, 10)`. `atoi(text)`
     is its lowest 32 bits (`atoi`: 2^31 gives -2^31, 2^63 gives -1).
10. `strtod(text, end)` reads the longest number at the start: digits with a
    point and an exponent, `0x` with hexadecimal digits and an exponent of
    two after `p`, `inf`, `infinity`, `nan` and `nan(…)`, in capitals or not.
    It gives the nearest `Float64`, `inf` past the largest, and 0 with `end`
    at the start when there is no number. `atof(text)` is `strtod(text, 0)`,
    and `strtof` gives the nearest `Float32`, rounded once.
    - A result past the largest, or below the smallest normal number and not
      exact, sets `errno` to 34.

**Arithmetic.**

11. `abs`, `labs` and `llabs` give the magnitude. `div(a, b)` and `ldiv` give
    the quotient, rounded to 0, and the remainder, which has the sign of `a`.
12. `sqrt`, `fabs`, `floor`, `ceil`, `trunc`, `round` (halves away from 0),
    `rint` and `nearbyint` (halves to even), `fmod`, `remainder`, `fmax`,
    `fmin`, `copysign`, `fdim`, `frexp`, `ldexp` and `modf` give the exact
    result, rounded to the nearest `Float64`, as the C standard says; `sqrtf`
    and the others with an `f` do so for `Float32`. `lround` and `lrint` give
    an integer. `fmod(x, 0)` is `nan`, `fmax(x, nan)` is `x`.
    - `pow`, `exp`, `sin`, `log` and the like are close to the exact result,
      and the last digit is the library's own: `cbrt(27)` is
      3.0000000000000004. They are what `std.math` gives for the same
      argument, where it has them.
    - `pow(x, 0)` and `pow(1, y)` are 1, also for a `nan`. For a `y` that is no
      whole number and `x` below 0 it is `nan`, with `errno` 33. `pow(0, y)` for
      `y` below 0 is an infinity, and for an infinite `y` only the magnitude of
      `x` counts. A result past the largest, or 0 for an exact one that is not,
      sets `errno` to 34 (`pow_special`, `pow_errors`).
    - `hypot(x, y)` is the root of `x * x + y * y` with no step out of range. An
      infinity counts more than a `nan` (`hypot_*`).
    - `nan(text)` is a `nan` for any text.

**A function of the program.**

13. `qsort(at, k, n, f)` sorts `k` elements of `n` bytes by `f(a, b)`, which
    is declared `abi("C")` and gives a number below, equal to or above 0. It
    is a merge sort: the first half is `k / 2` elements, each half is sorted
    first, and an element of the first half goes first when `f` gives 0 or
    less. So equal elements keep their order (`qsort_stable`,
    `qsort_records`), and the calls come in the order that `qsort_calls`
    shows. With less than two elements it calls nothing (`qsort_none`).
14. `bsearch(key, at, k, n, f)` looks at the element `(low + high) / 2` of
    those that are left, and calls `f(key, element)`. It gives the address of
    the first that gives 0, or nothing (`bsearch`, `bsearch_dup`).

**Errors.**

15. A C function that fails sets the number of the last error, and one that
    succeeds leaves it (`errno_stays`). `get_errno()` of `std.ffi` gives it
    as an `ErrNo`, and `set_errno(e)` sets it.
    - `ErrNo(n)` holds the `Int32` `n`, its `value`. It prints the message of
      `strerror(n)`, such as `No such file or directory`, or
      `Unknown error 1000`, and its `repr` is `ErrNo(value=Int32(4))`. `==`
      and `!=` compare two of them, and not one and a number
      (`typeMismatch`). `ErrNo.ENOENT` and the others are constants, and
      `ErrNo.SUCCESS` is 0. Any other name is `unknownAttribute`.
    - `print` leaves the number as it is (`errno_kept`).
    - What it is before any call has failed is open: some runs start with 11.

**The environment.**

16. `getenv(name)` gives the value as a text, or nothing.
    `setenv(name, value, replace)` sets it, but keeps a value that is there
    when `replace` is 0. `unsetenv(name)` removes it. They give 0, or -1 for a
    name that is empty or has a `=`. `putenv(text)` takes `NAME=value`, and
    the environment then holds this very memory: a later change of it changes
    the value, or the name (`putenv`, `putenv_name`). `setenv` that replaces the
    value ends that (`putenv_setenv`). `getenv` gives an address in the text
    `NAME=value` (`putenv_same_block`).

**Writing.**

17. `snprintf(to, n, format, …)` writes at most `n - 1` bytes and a zero byte,
    nothing for `n` 0, and gives how many bytes the whole text has
    (`snprintf_cut`). `sprintf` has no bound.
    - The format takes the flags `-`, `+`, space, `#` and `0`, a width, a
      precision (each may be `*`), a size (`hh`, `h`, `l`, `ll`, `z`) and
      `d i u o x X c s p % f F e E g G`, as the C standard says. An argument
      of 64 bits for `%d` gives its lowest 32 (`snprintf_ints`).
    - **A `Float64` arrives only when the call names how many arguments are
      fixed**, `external_call["snprintf", c_int, num_fixed_args=3](…)`. The
      calls of a function with a variable number of arguments differ on this
      machine by a register that says that floats follow. Without it the text
      shows what happens to be there. Whole numbers and texts need no
      `num_fixed_args`.
    - **Calls with `num_fixed_args=n` agree on the first `n` arguments only**,
      on `n` and on the result, not on what follows (`va_kinds`, `va_more`).
      A call that gives another `n`, or none, is `conflictingSignature`
      (`va_fixed_two`, `va_exact_none`), and so is one whose fixed arguments
      or result are of other kinds (`va_fixed_part`, `va_result`). `n` may be
      0 (`va_zero`) or all of them (`va_all`), and not more.
    - `sscanf(text, format, …)` reads numbers the same way (`sscanf_two`).
18. `puts(text)`, `putchar(c)` and `printf(format, …)` write to the output of C,
    which has a buffer of its own. What they write comes out when the program
    ends, or at `fflush(0)`, after what `print` wrote in between (`puts`,
    `puts_flush`). `puts` gives the number of bytes with the line's end,
    `putchar` the byte.
    - `write(1, at, n)` and `dprintf(1, …)` write at once, in order with
      `print`. `write` to a number that is not open gives -1.

**Files.**

19. `fopen(path, mode)` opens a file: `r` to read, `w` to write it anew, `a`
    to write at its end, with `+` for both, and `b` changes nothing. It gives
    nothing when it fails, and sets `errno`: 2 when no such file is there, 22
    for another mode.
    - `fgets(to, n, f)` reads up to and with the end of a line, at most
      `n - 1` bytes, writes a zero byte after them, and gives `to`, or nothing
      at the end of the file. `fgetc(f)` gives a byte, or -1.
      `fread(to, size, k, f)` and `fwrite(at, size, k, f)` give how many whole
      elements they moved.
    - `fputs(text, f)` gives 1 and `fputc(c, f)` the byte. `ftell(f)` is the
      position, `fseek(f, n, how)` sets it as `lseek` does and gives 0,
      `rewind(f)` sets it to 0. `feof(f)` is 1 once a read came to the end,
      until the position is set.
    - `fclose(f)` gives 0. What was written is in the file after it.
    - `open(path, flags, rights)`, `openat` and `creat(path, rights)` take the
      flags of [the system](../system-calls/README.md), point 7. They give -1 and
      set `errno` where that gives an error (`openat`). `syscall(n, …)` makes the
      call `n` in the same way.
    - `pipe(to)` stores two numbers, `Int32`, at `to`: what is written to the
      second is read from the first, in order. A read gives what is there, and 0
      once it is empty and the second is closed. The ends have no position:
      `lseek` sets `errno` to 29 (`pipe`, `pipe_forms`).
    - `unlink(path)`, `remove(path)`, `mkdir(path, mode)`, `rmdir(path)` and
      `access(path, how)` give 0, or -1 and set `errno`.

**The rest.**

20. `srand(n)` starts the numbers of `rand()`, and a program that does not call
    it starts as after `srand(1)`: 1804289383, 846930886 (`rand`,
    `rand_unseeded`). `random()` gives the same ones.
    - **`atexit(f)`** gives 0, and `f`, a function of the program with no
      parameters, is called when the program ends: after `main` returns or
      raises, and at `exit`. The last one that was given is called first, and one
      given twice is called twice (`atexit`, `at_end_order`, `at_end_raises`). One
      that is given in such a call comes next (`at_end_nested`). What `print`
      and C wrote is there before the program ends (`at_end_c_output`).
    - `exit(n)` of C ends the program as Mojo's `exit` does. `_exit(n)` and
      `_Exit(n)` end it at once: nothing is called, and what C still keeps is
      lost (`at_end_c_exit_fast`, `exit_now`).
21. `gethostname`, `getentropy`, `getpid`, `sysconf`, `gettimeofday` and
    `pthread_mutex_*` give 0 or a number of the machine. The probes print only
    what every machine gives. What a lock does between threads is point 15 of
    [locks](../locks/README.md).
22. **`std.memory`** has four helpers that do the same for elements of a type.
    `unsafe_memcpy(dest=p, src=q, count=n)` copies `n` elements, and its
    arguments must have their names (`arityMismatch`). Both pointers are to
    one type, and `p` may change: `typeMismatch`. `unsafe_memset(p, byte, n)`
    and `unsafe_memset_zero(p, n)` set each byte of `n` elements, and
    `unsafe_memcmp(p, q, n)` gives -1, 0 or 1. `unsafe_destroy_n(p, n)`
    destroys `n` values in order and leaves their memory (`destroy_n`).

## Not recorded

- Programs that end with a signal: `abort`, memory given back twice, and a
  record of a file that is none. A pointer from `malloc` must go to `free` and
  not to `unsafe_free`, which ends the program.
- `snprintf` with a `Float64` and no `num_fixed_args`.
- What `errno` is after `exp`, or after `pow` where the compiler may compute the
  call, as it does for the power -1.
- Two calls of one function with results of different kinds, such as an `Int`
  and a pointer, which are `conflictingSignature` (c-calls).

## Status

Steps 1 to 3 are done, and `behind.json` lists what the model does not agree
on. Step 4 is the model of this folder and of c-texts, which stands on the
memory with addresses (#1903). Step 5 compared 45 random programs with 2,500
results, texts, numbers from texts, formats and numbers: all agree.
