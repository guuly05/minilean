import MiniLean.Source

def runFile (path : String) : IO UInt32 := do
  let contents? ← try
    pure (some (← IO.FS.readFile path))
  catch err =>
    IO.eprintln s!"{path}: error: {err}"
    pure none
  let some contents := contents? | return 1
  match MiniLean.checkSource contents with
  | .error err =>
      IO.eprintln (MiniLean.formatDiagnostic path contents err.position err.message)
      return 1
  | .ok results =>
      let mut rejected := false
      for result in results do
        if result.accepted then
          IO.println s!"{result.name}: accepted"
        else
          rejected := true
          let message := s!"{result.name}: {result.diagnostic.getD "Proof rejected"}"
          IO.eprintln (MiniLean.formatDiagnostic path contents result.position message)
      return if rejected then 1 else 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] =>
      IO.println "Usage: minilean <file> | --help | --version"
      IO.println "Check theorem declarations in a MiniLean source file."
      return 0
  | ["--version"] =>
      IO.println "MiniLean 0.1.0"
      return 0
  | [path] =>
      if path.startsWith "--" then
        IO.eprintln "Usage: minilean <file> | --help | --version"
        return 2
      runFile path
  | _ =>
      IO.eprintln "Usage: minilean <file> | --help | --version"
      return 2
