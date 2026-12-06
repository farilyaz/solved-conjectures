import SievePrefixTrace

set_option autoImplicit false

namespace ErdosSelfridgeInterval

structure SieveBlockPrefixes where
  cutoff : SievePrefix
  omittedAbove : SievePrefix
  lower : SievePrefix
  upper : SievePrefix
  deriving Lean.ToExpr

structure SievePrefixProposal where
  batches : List (List SievePrefixRow)
  inputs : List SieveBlockPrefixes
  deriving Lean.ToExpr

private def sievePrefixBoundaries : List Nat :=
  (List.range 16).map (fun i => 100500 + i * 250000) ++ [4000000]

open Lean Elab Term in
/-- Propose the prefix rows and the four values requested by each block. -/
local elab "readSievePrefixProposal" : term => do
  let source : System.FilePath := ⟨← getFileName⟩
  let some directory := source.parent
    | throwError "cannot locate the finite-sieve verifier"
  let proc ← IO.Process.output {
    cmd := "python3"
    args := #["bridge.py", "--emit-prefix-trace"] ++
      sievePrefixBoundaries.toArray.map (fun n => "--prefix-boundary=" ++ toString n)
    cwd := some directory
  }
  if proc.exitCode != 0 then
    throwError "bridge.py failed: {proc.stderr}"
  let rows ← (proc.stdout.trimAscii.toString.splitOn "\n").mapM fun line => do
    let some [cutoff, length, low, high, squares, inverse, count] :=
        (line.splitOn " ").mapM String.toNat?
      | throwError "invalid prefix trace row: {line}"
    return (⟨cutoff, length, ⟨low, high, squares, inverse, count⟩⟩ : SievePrefixRow)
  let table := rows.toArray
  let atCutoff (cutoff : Nat) : TermElabM SievePrefix := do
    let some row := table.find? (fun row => row.cutoff == cutoff)
      | throwError "missing prefix at cutoff {cutoff}"
    return row.totals
  let inputs : List SieveBlockPrefixes ← finiteSieveBlocks.mapM fun block => do
    return ⟨← atCutoff block.cutoff, ← atCutoff block.omittedAbove,
      ← atCutoff block.lower, ← atCutoff block.upper⟩
  let batches := (0 :: sievePrefixBoundaries).zip sievePrefixBoundaries |>.map fun (lo, hi) =>
    rows.filter fun row => lo < row.cutoff && row.cutoff ≤ hi
  return toExpr (⟨batches, inputs⟩ : SievePrefixProposal)

set_option maxRecDepth 131072 in
noncomputable def sievePrefixProposal : SievePrefixProposal := readSievePrefixProposal

noncomputable def sieveBatchRows (i : Nat) : List SievePrefixRow :=
  sievePrefixProposal.batches[i]?.getD []

noncomputable def sieveTraceRows : List SievePrefixRow :=
  sieveBatchRows 0 ++
    sieveBatchRows 1 ++
    sieveBatchRows 2 ++
    sieveBatchRows 3 ++
    sieveBatchRows 4 ++
    sieveBatchRows 5 ++
    sieveBatchRows 6 ++
    sieveBatchRows 7 ++
    sieveBatchRows 8 ++
    sieveBatchRows 9 ++
    sieveBatchRows 10 ++
    sieveBatchRows 11 ++
    sieveBatchRows 12 ++
    sieveBatchRows 13 ++
    sieveBatchRows 14 ++
    sieveBatchRows 15 ++
    sieveBatchRows 16

end ErdosSelfridgeInterval
