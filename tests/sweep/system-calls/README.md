# Feature: calls of the system without C

A feature of the rule loop (#1907)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
program calls Linux itself, with the instruction for it, as the newest Lojok
does for its files and its memory. What the calls do to files and memory is what
the C functions of the same names do
([c-functions](../c-functions/README.md)).

In one sentence: the program names the register that each argument goes to, and
the system gives a number, which is the negative of the error's own number when
the call fails.

## Rule

**The call.** `inlined_assembly["syscall", R, constraints=C](n, a, b, …)`, from
`std.sys` or `std.sys._assembly`.

1. `C` is a list with commas between its parts: `={rax}` for the result, one
   register in braces for each argument, and `~{rcx}`, `~{r11}` and `~{memory}`
   for what the call changes. The number of the call goes to `rax`, and its
   arguments to `rdi`, `rsi`, `rdx`, `r10`, `r8` and `r9`, in this order.
   - The arguments may stand in any order, and those that the call does not
     read may be left out (`f_order`, `f_short`). `0` is the register of the
     result (`f_tied`).
   - Both texts may be constants or parameters (`f_const`, `f_param`).
   - An argument is a number, an address or a struct of one (`f_ptr`,
     `f_struct`), and is evaluated as for any call (`f_order_args`).
   - `R` gets the low bits of the result: `-9` as an `Int32`, and 2^64 - 9 as a
     `UInt64` (`f_i32`, `f_u64`). With `NoneType` the constraints name no
     result (`f_none`).
2. Two calls may pass different types (`f_two_kinds`), other than two calls of
   one C function: this is no function.
3. A call does not run at compile time: `failedEvaluation` (`f_ct`, `f_ctif`).
4. The system reads the low 32 bits of the number, and of an argument that C
   declares as an `int` (`f_highword`, `*_high`).
5. A number that is no call gives -38 (`f_unknown`, `unknown`).

**The calls.** Each error is written with its number.

| Call | Arguments | Result |
|---|---|---|
| 0 `read` | file, address, count | how many bytes it copied |
| 1 `write` | file, address, count | how many bytes it copied |
| 3 `close` | file | 0 |
| 8 `lseek` | file, offset, from where | the new position |
| 9 `mmap` | address, size, protection, flags, file, offset | the address |
| 11 `munmap` | address, size | 0 |
| 28 `madvise` | address, size, advice | 0 |
| 39 `getpid` | none | the number of the program |
| 59 `execve` | path, arguments, variables | none, if it works |
| 98 `getrusage` | whose, address | 0 |
| 228 `clock_gettime` | clock, address | 0 |
| 257 `openat` | directory, path, flags, rights | the file |

6. A file number that is not open is -9. An address below the first page that
   may be used is -14, if the call would read or write there: `read` at the end
   of a file gives 0 (`r_errors_end`).
7. `openat` gives the lowest number that is free (`o_basic`). The directory -100
   is the one where the program runs, and another one counts only if the path
   does not start with `/` (`o_dirfd`, `o_abs`, `dirat`). A path that leads
   nowhere is -2, one through a file, or from a file as the directory, -20
   (`o_errors`), a directory opened to be written -21 (`o_flags`).
   - The two lowest bits of the flags say what the program will do: 0 read, 1
     write, 2 both, and 3 neither, which is no error (`modes`, `o_flag3`).
     Another use of the file is -9.
   - `0x40` makes a file that is not there, with the rights in the last
     argument, and with `0x80` too a file that is there is -17 (`creat`).
     `0x200` drops what the file holds, also of one opened to be read
     (`trunc`). With `0x400` each write goes to the end (`append`).
   - `0x10000` takes only a directory, else -20, and is -22 beside `0x40`
     (`dirflag`). With `0x20000` a link at the end of the path is -40
     (`nofollow`).
   - `0x200000` gives a number that stands for the name: reading, writing and
     moving are -9. Beside it only the two flags before count (`opath`).
   - The other flags change nothing here, those that there are not too
     (`ignored`, `bigflag`).
   - `/dev/null` is always empty, and what is written there is lost (`null`).
8. `read` of a directory is -21, of a negative count -14 (`r_errors`). The
   position is the one that the library's own file object has (`r_mojo`).
   `write` has the errors of `read`. It writes to 1 and 2 at once, in order with
   `print` (`write1`). A write past the end fills the gap with zero bytes
   (`writepast`).
9. `lseek` is as in C. A position below 0 or another last argument is -22, and
   standard input -29 (`s_errors`, `s_stdin`). A directory has a position too
   (`s_dir`, `dirops`), and that of `/dev/null` is always 0.
10. `mmap` looks at its arguments in this order (`m_errors`, `m_errors2`): an
    offset that is no multiple of a page is -22, without the flag 0x20 a file
    that is not open -9, a size of 0 -22, one that no address space has -12, a
    negative offset -75, the address as in 11, flags with neither 1 nor 2 -22, a
    file that is not open to be read -13, and a directory or standard input -19.
    - Memory of a file that is not shared (2) may be written, and the file stays
      as it is (`map_private`). Shared memory (1) that may be written needs a
      file open for both, else -13 (`map_shared`).
11. **The address** that a program asks for, a hint, is where the memory
    starts when all of the pages are free, rounded down to a page. Otherwise it
    is somewhere else (`m_hint*`, `m_file_at_twice`). With the flag 0x100000
    (`MAP_FIXED_NOREPLACE`) the memory is there or the call fails: -17 when a
    page is in use, by a value of the program too, -12 past the end of the
    address space, -22 for an address inside a page (`n_*`).
    - With the flag 0x10 (`MAP_FIXED`) the memory takes the place of what is
      there, with the same errors but -17 (`n_fixed`, `fixed`, `fixed_file`).
    - Memory that was given back is free again (`n_basic`). Two pieces side by
      side are one for `madvise` (`m_hint_side`).
12. `munmap` is as in C, with -22 for its errors (`g_unmap_errors`).
13. `madvise` gives -22 for an advice that there is not, an address inside a
    page or a negative size, also for a size of 0, and then -12 for a page not
    in use (`g_advise_errors`). The advice 23 (`MADV_POPULATE_WRITE`) is -22 for
    memory that may only be read (`g_populate_ro`, `g_advise_file`). The advice
    4 makes the pages zero again, or those of the file. Shared memory with no
    file keeps what it holds (`anon_shared`). Of a value that lies across
    the end of these pages, only the bytes in them become zero (`g_advise_struct`).
14. `execve` runs a file in place of the program, which is then over. `/proc/self/exe`
    is the program itself, with new arguments and variables (`x_self`). What C had
    not written yet is lost. A path
    that leads nowhere is -2, and a directory or a file that is no program -13
    (`x_exec_errors`).
15. **Clocks.** `clock_gettime` knows the clocks 0 to 7 and 11. 0, 5 and 11 show
    the date, and the others never go back (`t_clocks`, `clocks`, `clock_order`).
    Below 0, the lowest two bits must not both be set, and the rest names a
    program: -2 to -8 but -5 are clocks of the program itself (`t_negative`).
    Any other clock is -22, before the address is looked at (`t_errors`,
    `clocks_bad`).
    - `getrusage` is about the program (0), its thread (1), or the programs that
      it started (-1), of which there are none, so all numbers are 0. Anything
      else is -22 (`u_errors`, `usage`).

16. The end of the program, call 231, is behind (`en_syscall_exit`, #2501): it writes nothing that C
    still holds, as `_exit`.

## Not recorded

- Other text than `syscall`, constraints that leave out what the call changes,
  a register that is no register, and more or fewer arguments than registers.
  The compiler takes most of these and builds a program that is not defined, or
  stops with a crash.
- `has_side_effect=False`: the compiler may leave out such a call.
- What depends on the machine: how much memory there is, an address below
  65,536, what the root of the file system holds, a file without a name
  (`0x400000`) or one read past the memory of the system (`0x4000`), moves of
  `lseek` to the data of a file (3 and 4), and
  `perf_event_open`, which Lojok calls only when it is asked to measure itself.
