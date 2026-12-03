
/-!
The files of the repository that the spec's checks read.
-/

namespace MojoSpecSite

/--
The paths, relative to `root`, of the files under `dir` whose names satisfy
`keep`, skipping directories whose names satisfy `skip`. An empty `dir` is
`root` itself.
-/
partial def filesUnder (root : System.FilePath) (dir : String) (skip keep : String → Bool) :
    IO (Array String) := do
  let mut out := #[]
  for e in ← (root / dir).readDir do
    let path := if dir.isEmpty then e.fileName else s!"{dir}/{e.fileName}"
    if ← (root / path).isDir then
      unless skip e.fileName do
        out := out ++ (← filesUnder root path skip keep)
    else if keep e.fileName then
      out := out.push path
  return out

end MojoSpecSite
