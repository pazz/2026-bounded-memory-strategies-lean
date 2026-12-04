-- Appended to a copy of FMS.lean in --no-build mode, or to an import of FMS.
open Lean in
run_cmd
  let mut files := #[]
  for p in ← System.FilePath.walkDir "FMS" do
    if p.extension == some "lean" then files := files.push p.toString
  let mods := (← getEnv).allImportedModuleNames.filter fun m => m != `FMS && (`FMS).isPrefixOf m
  let imports := mods.map fun m => ((modToFilePath "." m "lean").toString.dropPrefix "./").toString
  for f in files do
    unless imports.contains f do throwError "missing imported module for {f}"
  for f in imports do
    unless files.contains f do throwError "missing source for imported module {f}"
  IO.println "IMPORTS OK"
