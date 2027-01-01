import VersoManual
import MojoGrimoire.Parse.TemporarySource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Links and temporary files of the library" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.linkSources MojoGrimoire.Parse.pathStatusSource
*Rule: links and the working directory.* `symlink(target, p)` makes a link at `p`,
and `link(a, p)` gives a file a second name. `islink` and `lexists` ask about the
link itself, as `lstat` does. `realpath` gives the path from the root with no
link in it. `chdir` changes the directory that paths lead from, and `cwd()` gives
it. No file of a run is a terminal, so `isatty` is false. But it ends the run for a number from 0 on whose low 32 bits are a number below 0, which no file can have.
:::

:::readable MojoGrimoire.Parse.statusSource MojoGrimoire.Parse.statusFields MojoGrimoire.Parse.bindStatus MojoGrimoire.Parse.kindSources
*Rule: `stat`.* The result has the fields `st_mode`, `st_size` and `st_nlink`: the
kind and the rights, the number of bytes, and the number of names. The functions
of `std.stat`, such as `S_ISDIR`, look for one kind in `st_mode`. They take any value that converts to an `Int`. The size and the
number of names of a directory are outside the subset.

The user and the group of every file are 0, as is what `getuid()` gives. The three
times `st_atimespec`, `st_mtimespec` and `st_ctimespec` are the same fixed one, with
the fields `tv_sec` and `tv_nsec` and the method `as_nanoseconds`. The text of the
result lists the fields after `os.stat_result(`, and holds a `?` for each number that
belongs to the disk.
:::

:::readable MojoGrimoire.Parse.temporaryNames MojoGrimoire.Parse.temporaryDirectorySource MojoGrimoire.Parse.temporarySources MojoGrimoire.Parse.temporaryWith
*Rule: `std.tempfile`.* The name of a temporary file or directory is a prefix,
eight random characters and a suffix. It is in `dir`, or else in the directory
that `TMPDIR`, `TEMP` or `TMP` names, or else in `/tmp`. To choose that directory
uses up eight random numbers.

- `mkdtemp` makes a directory and gives its path. If 10000 names cannot be used, it
  raises.
- `TemporaryDirectory` makes one too, and a `with` removes it at its end, with all
  that is in it. An error of the block leaves the `with`, and then no error of the
  removal does.
- `NamedTemporaryFile` opens a file. It is removed when the value dies, when it is
  closed, and at the end of a `with`, unless `delete` is `False`. It has `write` and
  `write_bytes`, but does not conform to `Writer`. Its field `_file_handle` is the open file.
:::

```pins
MojoGrimoire.Parse.linkSources 12625374068132172386

MojoGrimoire.Parse.pathStatusSource 3631125752884923460

MojoGrimoire.Parse.statusSource 120006941068722320

MojoGrimoire.Parse.statusFields 13332955371953724253

MojoGrimoire.Parse.bindStatus 12585975766050266022

MojoGrimoire.Parse.kindSources 7107501327024925893

MojoGrimoire.Parse.temporaryNames 10709142797353446460

MojoGrimoire.Parse.temporaryDirectorySource 16365845340498462304

MojoGrimoire.Parse.temporarySources 10261464356455557943

MojoGrimoire.Parse.temporaryWith 6929832897166667160
```
