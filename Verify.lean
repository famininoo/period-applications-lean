import Lean.Replay

/-!
Standalone proof audit. Use the same LEAN_PATH used for compilation.

    lean --run Verify.lean Module.Name Theorem.One Theorem.Two
    lean --run Verify.lean --scan Module.Name Theorem.One
    lean --run Verify.lean --over upstream.txt Module.Name Theorem.One

No tactic extensions from the project are activated here. The traversal
includes the dependencies of proof terms and all mutually inductive blocks.
Any nonstandard axiom, unsafe declaration or partial declaration reachable
from a target stops the audit. The Lean kernel replays the selected constants
in a fresh environment by default. The --scan mode only audits the graph.
The --over mode replays the application against the already compiled
Mathlib and OAI modules named in a text file. This lets the reader isolate
the applications from the cost of rechecking the foundational library.
The final check in either replay mode compares the selected theorem types
and proof terms to the originals.
-/
open Lean

private def dependencies (ci : ConstantInfo) : NameSet :=
  let primary := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo ind => primary ++ NameSet.ofList ind.all
  | .quotInfo _ => primary.insert `Eq
  | _ => primary

private def closure (env : Kernel.Environment) (targets : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut picked : Std.HashMap Name ConstantInfo := {}
  let mut pending := targets
  let mut axioms : NameSet := {}
  let mut last := 0
  let mut oai := 0
  repeat
    if pending.isEmpty then break
    let mut next : NameSet := {}
    for n in pending do
      if picked.contains n then continue
      let some ci := env.find? n
        | throw (IO.userError s!"missing dependency {n}")
      if ci.name != n || ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"unexpected declaration {n}")
      if ci matches .axiomInfo _ then
        unless [`propext, `Classical.choice, `Quot.sound].contains n do
          throw (IO.userError s!"unexpected axiom {n}")
        axioms := axioms.insert n
      if (`OAI).isPrefixOf n then oai := oai + 1
      picked := picked.insert n ci
      for d in dependencies ci do
        if !picked.contains d then next := next.insert d
    pending := next.toList.toArray
    if picked.size ≥ last + 100000 then
      IO.println s!"Collected {picked.size} declarations"
      (← IO.getStdout).flush
      last := picked.size
  IO.println s!"Reachable declarations {picked.size}, including {oai} in OAI"
  IO.println s!"Reachable axioms {axioms.toList}"
  return picked

def main (args : List String) : IO Unit := do
  let scan := args.head? == some "--scan"
  let over := args.head? == some "--over"
  let actual := if scan then args.drop 1 else if over then args.drop 2 else args
  let mod :: head :: rest := actual
    | throw (IO.userError "usage: lean --run Verify.lean Module.Name Theorem.One [Theorem.Two ...]")
  let targets := ((head :: rest).map String.toName).toArray
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {} (trustLevel := 0)
    (loadExts := false) (level := .private)
  IO.println s!"Imported {mod}, {targets.size} targets"
  (← IO.getStdout).flush
  for n in targets do
    unless env.toKernelEnv.find? n matches some (.thmInfo _) do
      throw (IO.userError s!"expected a theorem {n}")
  let picked ← closure env.toKernelEnv targets
  (← IO.getStdout).flush
  if scan then
    IO.println "PASS dependency and axiom audit only"
    return
  let base ← if over then do
    let path := (args[1]?).getD ""
    let words := (← IO.FS.readFile path).splitToList (·.isWhitespace)
    let names := (words.filter (!·.isEmpty)).map String.toName
    for n in names do
      unless (`Mathlib).isPrefixOf n || (`OAI).isPrefixOf n do
        throw (IO.userError s!"unexpected base import {n}")
    let imports := names.toArray.map (fun n => ({module := n} : Import))
    let b ← importModules imports {} (trustLevel := 0) (loadExts := false) (level := .private)
    pure b.toKernelEnv
  else do pure (← mkEmptyEnvironment).toKernelEnv
  for n in targets do
    if (base.find? n).isSome then
      throw (IO.userError s!"target already exists in the base {n}")
  let remaining := if over then picked.filter (fun n _ => (base.find? n).isNone) else picked
  IO.println s!"Submitting {remaining.size} selected declarations for kernel replay."
  (← IO.getStdout).flush
  let fresh ← base.replay remaining
  for n in targets do
    let some (.thmInfo old) := env.toKernelEnv.find? n
      | throw (IO.userError s!"missing original target {n}")
    let some (.thmInfo checked) := fresh.find? n
      | throw (IO.userError s!"missing replayed target {n}")
    unless checked.type == old.type && checked.value == old.value do
      throw (IO.userError s!"replayed theorem differs at {n}")
    IO.println s!"PASS {n}"
  if over then
    IO.println "Application replay passed over the listed compiled dependencies."
  else
    IO.println "All selected proofs replayed in the fresh Lean kernel."
