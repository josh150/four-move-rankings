module

public import Lean
public import Lean.Replay

@[expose] public section
/- Recheck the project declarations in a fresh kernel environment containing
   the library imports only. Run via check.sh. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`Solution]
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in modules do
    -- Since the module-system port, the public olean alone can contain
    -- an opaque signature. Replay the full declaration from the private part.
    let path ← findOLean mod
    let parts ← readModuleDataParts #[path, path.addExtension "server", path.addExtension "private"]
    for (data, _) in parts do
      for i in data.imports do
        if !modules.contains i.module && !imports.any (·.module == i.module) then
          imports := imports.push i
      for c in data.constants do
        decls := decls.insert c.name c
  let env ← importModules imports {}
  let targets := #[`Gap.separation, `Gap.rigidity, `Binary.upper,
                   `Gap.valid_iff, `Gap.card_Q, `Gap.familyBound]
  for t in targets do
    if env.contains t then throw (IO.userError s!"already loaded: {t}")
    unless (decls[t]?).any (fun c => c matches .thmInfo _) do
      throw (IO.userError s!"missing proof body: {t}")
  let checked ← Kernel.Environment.replay decls env.toKernelEnv
  for t in targets do
    unless (checked.find? t).isSome do throw (IO.userError s!"missing theorem: {t}")
  IO.println s!"Kernel replay passed for {targets.size} targets in Solution."
