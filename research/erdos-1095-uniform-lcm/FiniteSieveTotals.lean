import FiniteSievePrimeList
import SievePrefixTrace

set_option autoImplicit false

namespace ErdosSelfridgeInterval

deriving instance Lean.ToExpr for SievePrefix, SievePrefixRow, SieveBlockPrefixIndices

private structure SievePrefixProposal where
  rows : List SievePrefixRow
  indices : List SieveBlockPrefixIndices
  deriving Lean.ToExpr

open Lean Elab Term in
/-- Propose the prefix rows and their indices. Both are checked against the Lean schedule. -/
local elab "readSievePrefixProposal" : term => do
  let source : System.FilePath := ⟨← getFileName⟩
  let some directory := source.parent
    | throwError "cannot locate the finite-sieve verifier"
  let proc ← IO.Process.output {
    cmd := "python3"
    args := #["bridge.py", "--emit-prefix-trace"]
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
  let index (cutoff : Nat) : TermElabM Nat := do
    let some i := table.findIdx? (fun row => row.cutoff == cutoff)
      | throwError "missing prefix at cutoff {cutoff}"
    return i
  let indices : List SieveBlockPrefixIndices ← finiteSieveBlocks.mapM fun block => do
    return ⟨← index block.cutoff, ← index block.omittedAbove,
      ← index block.lower, ← index block.upper⟩
  return toExpr (⟨rows, indices⟩ : SievePrefixProposal)

set_option maxRecDepth 131072 in
private noncomputable def sievePrefixProposal : SievePrefixProposal := readSievePrefixProposal

private def checkBlockPrefixTotals (rows : Array SievePrefixRow) :
    List (SieveBlock × SieveTotals) → List SieveBlockPrefixIndices → Bool
  | [], [] => true
  | (block, totals) :: records, indices :: rest =>
    decide (readSieveBlockTotals rows block indices = some totals) &&
      checkBlockPrefixTotals rows records rest
  | _, _ => false

private theorem checkBlockPrefixTotals_sound {ps : List Nat} {rows : List SievePrefixRow}
    (trace : checkSievePrefixTrace 0 SievePrefix.zero ps rows = true)
    {records : List (SieveBlock × SieveTotals)} {indices : List SieveBlockPrefixIndices}
    (checked : checkBlockPrefixTotals rows.toArray records indices = true)
    (geometry : ∀ r ∈ records, r.1.Geometry) :
    ∀ r ∈ records, r.2 = r.1.totalsFrom ps := by
  induction records generalizing indices with
  | nil => simp
  | cons r rest ih =>
    cases r with
    | mk block totals =>
      cases indices with
      | nil => simp [checkBlockPrefixTotals] at checked
      | cons index indices =>
        simp only [checkBlockPrefixTotals, Bool.and_eq_true, decide_eq_true_eq] at checked
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact readSieveBlockTotals_sound trace (geometry _ List.mem_cons_self) checked.1
        · exact ih checked.2 (fun r hr => geometry r (List.mem_cons_of_mem _ hr)) r hr

set_option maxRecDepth 524288 in
set_option maxHeartbeats 0 in
private theorem sievePrefixTrace_checked :
    checkSievePrefixTrace 0 SievePrefix.zero finiteSievePrimeList sievePrefixProposal.rows = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem sieveBlockPrefixTotals_checked :
    checkBlockPrefixTotals sievePrefixProposal.rows.toArray sieveMarginRecords
      sievePrefixProposal.indices = true := by
  decide +kernel

/-- Every proposed block total equals its exact sum over the certified prime catalogue. -/
theorem finiteSieveTotals_exact :
    ∀ block totals, (block, totals) ∈ sieveMarginRecords →
      totals = block.totalsFrom finiteSievePrimeList := by
  intro block totals h
  exact checkBlockPrefixTotals_sound sievePrefixTrace_checked sieveBlockPrefixTotals_checked
    (fun r hr => finiteSieveBlocks_all_geometric r.1 (List.of_mem_zip hr).1) (block, totals) h

/-- Each index in the finite sieve has a valid block with certified funding, density and
discrepancy bounds. -/
theorem finiteSieveBounds {k : Nat} (hlo : 100000 ≤ k) (hhi : k ≤ 4000000) :
    ∃ block totals, (block, totals) ∈ sieveMarginRecords ∧ block.Geometry ∧
      block.lower ≤ k ∧ k ≤ block.upper ∧
      2 ^ totals.exponent * (block.smallBases finiteSievePrimeList).prod ≤
        (block.omittedBases finiteSievePrimeList).prod ∧
      block.scaledDensityBound finiteSievePrimeList ≤
        (sieveScale : ℚ) * (block.densityCap totals : ℚ) ∧
      2 * k ^ (2 * (6 * block.densityCap totals - 1)) *
        2 ^ (3 * block.densityCap totals + 2) ≤ 2 ^ totals.exponent := by
  obtain ⟨block, totals, hrecord, hgeometry, ha, hb, hfund, hdiscrepancy⟩ :=
    finiteSieveBounds_of_exactTotals finiteSievePrimeList finiteSieveTotals_exact hlo hhi
  have hpositive : ∀ p ∈ finiteSievePrimeList, 0 < p := fun p hp =>
    ((finiteSievePrimeList_exact.2 p).mp hp).1.pos
  exact ⟨block, totals, hrecord, hgeometry, ha, hb, hfund,
    scaledDensityBound_le_cap hpositive (finiteSieveTotals_exact block totals hrecord)
      (proposedSieveMargins_atLeast463 hrecord).2.1, hdiscrepancy⟩

end ErdosSelfridgeInterval
