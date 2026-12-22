import Talia.Ref.FlatRun
import Talia.Ref.TraceRead
import Talia.Ref.LayoutRead

/-!
# The reference: the program

`talia-ref ENTRY.tal [BUDGET]` prints the count of reachable states and one line per job:
`job`, the name, the verdict (Holds, Counterexample, Witness, Unreachable, Deadlock or
`refused(reason)`) and, for an indexed instance, each index that fails. `--flat` prints the
same for the flat project that the rewrite gives; `--bad NAME` (hidden: for the refutations of
stage S2) prints it for a faulty walk; `--stopped` (hidden: for the probe of the stopped state)
prints the count of the stopped nodes of the graph; `--flat-text` prints that project; `--trace ENTRY.tal REPORT.json` checks the trace of each safety job of a
report of `talia check --json` (`TraceRead.lean`, `TraceCheck.lean`):
exit code 0 when it reads the report, 1 when it rejects the report or the report is not bound to the
files that it reads, 2 when a file cannot be read;
`--version` prints the output format of `--trace`, the Lean version and the classes out of
coverage; `--stage` prints whether the entry passes the check of
stage S1 (the hypothesis of the theorem `s1_check`), and on a second line each other hypothesis
of `s1_jobs` and each limit of the stage.
-/

open Talia.Ref

/-- The files of a project from the entry, as `loadFiles` reads them, each with its text, and each
name that a `use` line names and the folder does not hold. `--trace` binds the report to these
texts; `loadFiles` itself leaves a missing file out with no word. -/
partial def loadTexts (root : System.FilePath) (todo : List String) (done : List (File × String))
    (missing : List String) : IO (List (File × String) × List String) := do
  match todo with
  | [] => pure (done, missing)
  | nm :: rest =>
    if done.any (·.1.name == nm) || missing.contains nm then loadTexts root rest done missing
    else
      let path := root / (nm ++ ".tal")
      if ← path.pathExists then
        let text ← IO.FS.readFile path
        let f := Talia.Ref.readFile nm text
        loadTexts root (rest ++ f.uses.map (·.file)) (done ++ [(f, text)]) missing
      else loadTexts root rest done (missing ++ [nm])

/-- The project of an entry, as `loadProject` builds it, with the path and the text of each file
that it reads, the entry first, and the names that the folder does not hold. -/
def loadTraced (entry : System.FilePath) :
    IO (Project × List (String × String) × List String) := do
  let root : System.FilePath := match entry.parent with
    | some d => if d.toString.isEmpty then "." else d
    | none => "."
  let name := entry.fileStem.getD "main"
  let (files, missing) ← loadTexts root [name] [] []
  let p := finishProject { files := files.map (·.1), entry := name }
  pure (p, files.map (fun (f, t) => ((root / (f.name ++ ".tal")).toString, t)), missing)

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.eprintln "usage: talia-ref [--flat | --flat-text | --stage] ENTRY.tal [BUDGET] | --trace ENTRY.tal REPORT.json | --layout RECORD | --version"
    pure 2
  | "--flat" :: entry :: rest =>
    let budget := (rest.head?.bind String.toNat?).getD 3000
    let p ← loadProject entry
    for line in renderFlat p budget do
      IO.println line
    pure 0
  | "--bad" :: name :: entry :: rest =>
    let budget := (rest.head?.bind String.toNat?).getD 3000
    let p ← loadProject entry
    for line in renderBad name p budget do
      IO.println line
    pure 0
  | "--stopped" :: entry :: rest =>
    let budget := (rest.head?.bind String.toNat?).getD 3000
    let p ← loadProject entry
    match checkModel (selectSingle p) budget with
    | .ok m => IO.println s!"stopped\t{m.g.stopped.length}"
    | .error e => IO.println s!"all\t{(refusal e).word}"
    pure 0
  | "--stage" :: entry :: rest =>
    let budget := (rest.head?.bind String.toNat?).getD 3000
    let p ← loadProject entry
    for line in renderStage p budget do
      IO.println line
    pure 0
  | ["--version"] =>
    for line in versionLines do
      IO.println line
    pure 0
  | ["--trace", entry, report] =>
    let read : IO ((Project × List (String × String) × List String) × ByteArray) := do
      -- `loadProject` reads a missing file as a project with no file: the entry must exist.
      if !(← System.FilePath.pathExists entry) then throw (IO.userError s!"no file {entry}")
      let p ← loadTraced entry
      let bytes ← IO.FS.readBinFile report
      pure (p, bytes)
    match ← read.toBaseIO with
    | .error e =>
      IO.eprintln s!"talia-ref --trace: {e}"
      pure 2
    | .ok ((p, texts, missing), bytes) =>
      let (lines, code) := renderTraces p texts missing bytes
      for line in lines do
        IO.println line
      pure code
  | ["--layout", record] =>
    match ← (IO.FS.readBinFile record).toBaseIO with
    | .error e =>
      IO.eprintln s!"talia-ref --layout: {e}"
      pure 2
    | .ok bytes =>
      let (lines, code) := renderLayout bytes
      for line in lines do
        IO.println line
      pure code
  | "--layout" :: _ =>
    IO.eprintln "usage: talia-ref --layout RECORD"
    pure 2
  | "--trace" :: _ | "--version" :: _ =>
    IO.eprintln "usage: talia-ref --trace ENTRY.tal REPORT.json | --version"
    pure 2
  | "--flat-text" :: entry :: _ =>
    let p ← loadProject entry
    for line in renderFlatText p do
      IO.println line
    pure 0
  | entry :: rest =>
    let budget := (rest.head?.bind String.toNat?).getD 3000
    let p ← loadProject entry
    for line in render p budget do
      IO.println line
    pure 0
