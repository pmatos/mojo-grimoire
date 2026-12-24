# Feature: what C functions do

The other half of the feature of #1907
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what
the C functions do that the Lojok checker calls. How a program calls them is
in [c-calls](../c-calls/README.md). They are the functions of POSIX and GMP on
Linux with 64-bit words and pages of 4,096 bytes. An `Int` that is an address
is written *address* below.

## Rule

**Numbers from text**, `strtoull(text, end, base) -> UInt64`.

1. It skips blanks (space, `\t`, `\n`, `\v`, `\f`, `\r`), then reads `+` or `-`
   if there is one, then as many digits of the base as follow. It stores the
   address after the last digit at `end`, or the start of the text when there
   is no digit, and then gives 0.
   - Base 16 allows `0x` or `0X` before a digit. Base 0 is 16 after such a
     prefix, 8 after `0`, and 10 otherwise. Letters are digits from 10 on.
   - With `-`, the result is the negative modulo 2^64. A number of 2^64 or
     more, before the sign counts, gives 2^64 - 1.
   - For a base that is none (1, 37, a negative one), it gives 0 and stores
     nothing.

**Whole numbers of any size**, GMP. A number is a record of 16 bytes, here
two `UInt64` in a list. The program must not look into it.

2. `__gmpz_init(z)` makes it 0, and `__gmpz_clear(z)` gives it up.
   - `__gmpz_import(z, count, order, size, endian, nails, from)` with order
     -1, size 8, endian 0 and nails 0 sets it to the `count` words at `from`,
     the lowest first. Order 1 is the highest first, and other sizes, byte
     orders and nails work as GMP documents them (`gmp_import_forms`).
   - `__gmpz_size(z)` is the number of 64-bit words, 0 for 0.
     `__gmpz_export(to, count, -1, 8, 0, 0, z)` writes those words, and their
     number at `count` unless that is 0, and gives `to`. For 0 it writes
     nothing but the count.
   - `__gmpz_mul(r, a, b)`, `__gmpz_tdiv_q` (quotient), `__gmpz_tdiv_r`
     (remainder), `__gmpz_gcd(r, a, b)` and `__gmpz_pow_ui(r, a, n)` set `r`.
     `r` may be `a` or `b`. `gcd(0, 0)` is 0 and `x ** 0` is 1.
   - Dividing by 0 ends the program with a signal.

**Memory**, by pages.

3. `mmap(0, n, 3, flags, -1, 0)` with the flags `MAP_PRIVATE` and
   `MAP_ANONYMOUS` gives the address of `n` new zero bytes, up to the end of
   their last page. The address is a multiple of 4,096. `MAP_NORESERVE` lets
   `n` be 2^40; one that does not fit gives -1. So do a length of 0 or less,
   flags with neither private nor shared, and a file number that is none.
4. `munmap(a, n)` gives back the pages that hold the `n` bytes at `a`: a part
   of what `mmap` gave, too. It gives 0, also for pages that are not in use,
   and -1 when `a` is no multiple of 4,096 or `n` is 0 or less.
   - A later `mmap` may give the same address again. So a program must not
     use one that it gave back.
5. `madvise(a, n, what)` gives 0 when all pages are in use, and when `n` is 0,
   and -1 for an address that is no multiple of 4,096, a negative `n`, an
   unknown `what`, or a page not in use. It changes nothing that can be seen,
   but for `what` 4 (`MADV_DONTNEED`): new pages are zero again, up to the end
   of the last page, and pages of a file have the bytes of the file again. It
   does so to the pages in use also when it gives -1 for others (`advise_hole`).

**Files.**

6. `open(path, 0)` gives the lowest number not in use, 3 for the first, or
   -1. The path ends at its first zero byte. A directory opens too, and reading
   it gives -1. A path that goes on after a file, as `a.txt/` does, leads to
   nothing (`open_*`, `read_errors`).
7. An open file has a position. `lseek(fd, n, 0)` sets it to `n`,
   `lseek(fd, n, 1)` moves it by `n`, `lseek(fd, n, 2)` sets it to `n` past the
   end. It gives the new position, or -1 and changes nothing for a position
   below 0, another last argument or a number that is not open. A position past
   the end is allowed.
   - `read(fd, to, n)` copies at most `n` bytes from the position, moves it,
     and gives how many: 0 at the end.
   - Two `open` of one file have a position each.
8. `close(fd)` gives 0, or -1 for a number that is not open.
9. `mmap(0, n, 1, 2, fd, 0)` gives the bytes of the file, and zero bytes from
   its end to the end of the page. They stay after `close`. An offset that is
   no multiple of 4,096, or a length of 0, gives -1. A write to memory mapped
   to be read only ends the program with a signal. With protection 3 the
   write changes the memory and not the file.

**Threads.**

10. `pthread_attr_init`, `pthread_attr_setstacksize` and
    `pthread_attr_destroy` give 0. A stack of less than 16,384 bytes gives 22,
    and changes nothing.
11. `pthread_create(tid, attributes, f, x)` runs `f(x)` in a new thread,
    stores its number at `tid` and gives 0. `attributes` may be 0.
    `pthread_join(tid, to)` waits until it ends, gives 0, and stores what `f`
    returned at `to`, unless that is 0. `f` may take a pointer, and may give
    nothing. When the thread is joined at once, the
    program does what it would do if `f` were called in place of
    `pthread_create` (`th_*`). `exit` in a thread ends the program.

**Time and use.**

12. `clock_gettime(k, to)` stores seconds and nanoseconds and gives 0: `k` 0 is
    the date, 1 a clock that never goes back, 3 the time that the thread has
    used. Another `k` gives -1 and stores nothing. `nanosleep(time, 0)` waits
    at least as long and gives 0, or -1 when the nanoseconds are below 0 or
    not below 10^9. `getrusage(0, to)` fills 18 words, the fifth of them the
    most memory used, in kilobytes. `malloc_trim(0)` gives 0 or 1.

## Not recorded

- Files opened by C to be written or made. The random programs use
  `memfd_create`, which gives a file that has no name.
- Programs that end with a signal, and the insides of a GMP record.
- `strtoull` with the prefix `0b`, which newer C libraries read.
- `pthread_create` with a stack that cannot be had, which gives 11.
- `syscall`, which Lojok calls only when it is asked to measure itself.

## Tested by prediction

A script applies points 1 to 9 to random programs of about 65 calls each:
numbers from text in nine bases, GMP on numbers of up to 5 words, memory that
is mapped, written, read, advised and given back, and a file that is read,
sought in and mapped. One round of 12 programs found that memory given back can
be in use again at once. After that the script gave all 3,097 lines of 45 new
programs. The `random_*` probes are 14 other ones.

The model gives what the compiler gives on all 105,000 lines of 1,560 such
programs, once a page not in use no longer stopped `madvise` from clearing the
others (point 5).

## Status

All steps are done: the memory with addresses (#1903) carries these functions.
What the model does not agree on is in `behind.json`: it refuses `syscall`,
`malloc`, `exit` in a thread, a call of `open` beside `with open(…)`, and any
use of a text for C but to pass it to a C function.
