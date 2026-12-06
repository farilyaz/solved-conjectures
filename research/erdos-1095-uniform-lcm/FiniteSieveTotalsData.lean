import FiniteSievePrimeData
import SievePrefixTrace

set_option autoImplicit false

namespace ErdosSelfridgeInterval

private structure SieveBlockPrefixes where
  cutoff : SievePrefix
  omittedAbove : SievePrefix
  lower : SievePrefix
  upper : SievePrefix
  deriving Lean.ToExpr

private structure SievePrefixProposal where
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
private noncomputable def sievePrefixProposal : SievePrefixProposal := readSievePrefixProposal

private noncomputable def sieveBatchRows (i : Nat) : List SievePrefixRow :=
  sievePrefixProposal.batches[i]?.getD []

private noncomputable def sieveTraceRows : List SievePrefixRow :=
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

private def blockRequests :
    List (SieveBlock × SieveTotals) → List SieveBlockPrefixes → List (Nat × SievePrefix)
  | (block, _) :: records, values :: rest =>
    (block.cutoff, values.cutoff) :: (block.omittedAbove, values.omittedAbove) ::
      (block.lower, values.lower) :: (block.upper, values.upper) :: blockRequests records rest
  | _, _ => []

private def checkBlockPrefixTotals :
    List (SieveBlock × SieveTotals) → List SieveBlockPrefixes → Bool
  | [], [] => true
  | (_, totals) :: records, values :: rest =>
    decide (totalsFromPrefixes values.cutoff values.omittedAbove values.lower values.upper = totals) &&
      checkBlockPrefixTotals records rest
  | _, _ => false

private inductive SieveCutoff where
  | small | omitted | lower | upper

private def SieveCutoff.request (kind : SieveCutoff)
    (record : SieveBlock × SieveTotals) (values : SieveBlockPrefixes) : Nat × SievePrefix :=
  match kind with
  | .small => (record.1.cutoff, values.cutoff)
  | .omitted => (record.1.omittedAbove, values.omittedAbove)
  | .lower => (record.1.lower, values.lower)
  | .upper => (record.1.upper, values.upper)

private def columnRequests (kind : SieveCutoff)
    (records : List (SieveBlock × SieveTotals)) (inputs : List SieveBlockPrefixes) :
    List (Nat × SievePrefix) := records.zipWith kind.request inputs

private theorem blockRequests_mem_column {r : Nat × SievePrefix}
    {records : List (SieveBlock × SieveTotals)} {inputs : List SieveBlockPrefixes}
    (hr : r ∈ blockRequests records inputs) :
    ∃ kind : SieveCutoff, r ∈ columnRequests kind records inputs := by
  induction records generalizing inputs with
  | nil => simp [blockRequests] at hr
  | cons record rest ih =>
    cases record
    cases inputs with
    | nil => simp [blockRequests] at hr
    | cons values inputs =>
      simp only [blockRequests, List.mem_cons] at hr
      rcases hr with h | h | h | h | h
      · exact ⟨.small, h ▸ List.mem_cons_self⟩
      · exact ⟨.omitted, h ▸ List.mem_cons_self⟩
      · exact ⟨.lower, h ▸ List.mem_cons_self⟩
      · exact ⟨.upper, h ▸ List.mem_cons_self⟩
      · obtain ⟨kind, hk⟩ := ih h
        exact ⟨kind, List.mem_cons_of_mem _ hk⟩

/-- Scan one ordered cutoff column against the trace without repeated table lookups. -/
private def checkRequests : List (Nat × SievePrefix) → List (Nat × SievePrefix) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | r :: rest, p :: ps =>
    if r = p then checkRequests rest ps else checkRequests (r :: rest) ps

private theorem checkRequests_sound {requests available : List (Nat × SievePrefix)}
    (checked : checkRequests requests available = true) {r : Nat × SievePrefix}
    (hr : r ∈ requests) : r ∈ available := by
  induction available generalizing requests with
  | nil => cases requests <;> simp [checkRequests] at checked hr
  | cons head rest ih =>
    cases requests with
    | nil => simp at hr
    | cons request requests =>
      by_cases h : request = head
      · simp only [checkRequests, h, ite_true] at checked
        rcases List.mem_cons.mp hr with rfl | hr
        · exact h.symm ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih checked hr)
      · simp only [checkRequests, h, ite_false] at checked
        exact List.mem_cons_of_mem _ (ih checked hr)

private theorem requests_exact {ps : List Nat} {rows : List SievePrefixRow}
    {records : List (SieveBlock × SieveTotals)} {inputs : List SieveBlockPrefixes}
    (trace : ∀ row ∈ rows, row.totals = sievePrefix ps row.cutoff)
    (checked : ∀ kind, checkRequests (columnRequests kind records inputs)
      (rows.map (fun r => (r.cutoff, r.totals))) = true) :
    ∀ r ∈ blockRequests records inputs, r.2 = sievePrefix ps r.1 := by
  intro r hr
  obtain ⟨kind, hk⟩ := blockRequests_mem_column hr
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (checkRequests_sound (checked kind) hk)
  exact trace row hrow

private theorem checkBlockPrefixTotals_sound {ps : List Nat}
    {records : List (SieveBlock × SieveTotals)} {inputs : List SieveBlockPrefixes}
    (checked : checkBlockPrefixTotals records inputs = true)
    (exactRequest : ∀ r ∈ blockRequests records inputs, r.2 = sievePrefix ps r.1)
    (geometry : ∀ r ∈ records, r.1.Geometry) :
    ∀ r ∈ records, r.2 = r.1.totalsFrom ps := by
  induction records generalizing inputs with
  | nil => simp
  | cons r rest ih =>
    cases r with
    | mk block totals =>
      cases inputs with
      | nil => simp [checkBlockPrefixTotals] at checked
      | cons values inputs =>
        simp only [checkBlockPrefixTotals, Bool.and_eq_true, decide_eq_true_eq] at checked
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · have hy := exactRequest (block.cutoff, values.cutoff) (by simp [blockRequests])
          have hz := exactRequest (block.omittedAbove, values.omittedAbove) (by simp [blockRequests])
          have ha := exactRequest (block.lower, values.lower) (by simp [blockRequests])
          have hb := exactRequest (block.upper, values.upper) (by simp [blockRequests])
          dsimp only at hy hz ha hb
          rw [← checked.1, hy, hz, ha, hb]
          exact totalsFromPrefixes_eq block ps (geometry _ List.mem_cons_self)
        · have htail : ∀ r ∈ blockRequests rest inputs, r.2 = sievePrefix ps r.1 := by
            intro r hr
            exact exactRequest r (by simp [blockRequests, hr])
          exact ih checked.2 htail (fun r hr => geometry r (List.mem_cons_of_mem _ hr)) r hr

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem sieveBlockPrefixTotals_checked :
    checkBlockPrefixTotals sieveMarginRecords sievePrefixProposal.inputs = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem sieveBlockRequests_checked (kind : SieveCutoff) :
    checkRequests (columnRequests kind sieveMarginRecords sievePrefixProposal.inputs)
      (sieveTraceRows.map (fun r => (r.cutoff, r.totals))) = true := by
  cases kind <;> decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch00_checked :
    checkSievePrefixBatch 0 100500 SievePrefix.zero
      firstBlockPrimeList (sieveBatchRows 0) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch01_checked :
    checkSievePrefixBatch 100500 350500 (lastSievePrefix (sieveBatchRows 0))
      (primeWindowValues sieveWindows01) (sieveBatchRows 1) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch02_checked :
    checkSievePrefixBatch 350500 600500 (lastSievePrefix (sieveBatchRows 1))
      (primeWindowValues sieveWindows02) (sieveBatchRows 2) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch03_checked :
    checkSievePrefixBatch 600500 850500 (lastSievePrefix (sieveBatchRows 2))
      (primeWindowValues sieveWindows03) (sieveBatchRows 3) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch04_checked :
    checkSievePrefixBatch 850500 1100500 (lastSievePrefix (sieveBatchRows 3))
      (primeWindowValues sieveWindows04) (sieveBatchRows 4) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch05_checked :
    checkSievePrefixBatch 1100500 1350500 (lastSievePrefix (sieveBatchRows 4))
      (primeWindowValues sieveWindows05) (sieveBatchRows 5) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch06_checked :
    checkSievePrefixBatch 1350500 1600500 (lastSievePrefix (sieveBatchRows 5))
      (primeWindowValues sieveWindows06) (sieveBatchRows 6) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch07_checked :
    checkSievePrefixBatch 1600500 1850500 (lastSievePrefix (sieveBatchRows 6))
      (primeWindowValues sieveWindows07) (sieveBatchRows 7) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch08_checked :
    checkSievePrefixBatch 1850500 2100500 (lastSievePrefix (sieveBatchRows 7))
      (primeWindowValues sieveWindows08) (sieveBatchRows 8) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch09_checked :
    checkSievePrefixBatch 2100500 2350500 (lastSievePrefix (sieveBatchRows 8))
      (primeWindowValues sieveWindows09) (sieveBatchRows 9) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch10_checked :
    checkSievePrefixBatch 2350500 2600500 (lastSievePrefix (sieveBatchRows 9))
      (primeWindowValues sieveWindows10) (sieveBatchRows 10) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch11_checked :
    checkSievePrefixBatch 2600500 2850500 (lastSievePrefix (sieveBatchRows 10))
      (primeWindowValues sieveWindows11) (sieveBatchRows 11) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch12_checked :
    checkSievePrefixBatch 2850500 3100500 (lastSievePrefix (sieveBatchRows 11))
      (primeWindowValues sieveWindows12) (sieveBatchRows 12) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch13_checked :
    checkSievePrefixBatch 3100500 3350500 (lastSievePrefix (sieveBatchRows 12))
      (primeWindowValues sieveWindows13) (sieveBatchRows 13) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch14_checked :
    checkSievePrefixBatch 3350500 3600500 (lastSievePrefix (sieveBatchRows 13))
      (primeWindowValues sieveWindows14) (sieveBatchRows 14) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch15_checked :
    checkSievePrefixBatch 3600500 3850500 (lastSievePrefix (sieveBatchRows 14))
      (primeWindowValues sieveWindows15) (sieveBatchRows 15) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem prefixBatch16_checked :
    checkSievePrefixBatch 3850500 4000000 (lastSievePrefix (sieveBatchRows 15))
      (primeWindowValues sieveWindows16) (sieveBatchRows 16) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
private theorem sievePrefixTrace_exact :
    ∀ row ∈ sieveTraceRows, row.totals = sievePrefix finiteSievePrimeList row.cutoff := by
  have h00 := checkSievePrefixBatch_sound prefixBatch00_checked
  have h01 := h00.append (checkSievePrefixBatch_sound prefixBatch01_checked)
    (show 0 ≤ 100500 by decide) (show 100500 ≤ 350500 by decide)
  have h02 := h01.append (checkSievePrefixBatch_sound prefixBatch02_checked)
    (show 0 ≤ 350500 by decide) (show 350500 ≤ 600500 by decide)
  have h03 := h02.append (checkSievePrefixBatch_sound prefixBatch03_checked)
    (show 0 ≤ 600500 by decide) (show 600500 ≤ 850500 by decide)
  have h04 := h03.append (checkSievePrefixBatch_sound prefixBatch04_checked)
    (show 0 ≤ 850500 by decide) (show 850500 ≤ 1100500 by decide)
  have h05 := h04.append (checkSievePrefixBatch_sound prefixBatch05_checked)
    (show 0 ≤ 1100500 by decide) (show 1100500 ≤ 1350500 by decide)
  have h06 := h05.append (checkSievePrefixBatch_sound prefixBatch06_checked)
    (show 0 ≤ 1350500 by decide) (show 1350500 ≤ 1600500 by decide)
  have h07 := h06.append (checkSievePrefixBatch_sound prefixBatch07_checked)
    (show 0 ≤ 1600500 by decide) (show 1600500 ≤ 1850500 by decide)
  have h08 := h07.append (checkSievePrefixBatch_sound prefixBatch08_checked)
    (show 0 ≤ 1850500 by decide) (show 1850500 ≤ 2100500 by decide)
  have h09 := h08.append (checkSievePrefixBatch_sound prefixBatch09_checked)
    (show 0 ≤ 2100500 by decide) (show 2100500 ≤ 2350500 by decide)
  have h10 := h09.append (checkSievePrefixBatch_sound prefixBatch10_checked)
    (show 0 ≤ 2350500 by decide) (show 2350500 ≤ 2600500 by decide)
  have h11 := h10.append (checkSievePrefixBatch_sound prefixBatch11_checked)
    (show 0 ≤ 2600500 by decide) (show 2600500 ≤ 2850500 by decide)
  have h12 := h11.append (checkSievePrefixBatch_sound prefixBatch12_checked)
    (show 0 ≤ 2850500 by decide) (show 2850500 ≤ 3100500 by decide)
  have h13 := h12.append (checkSievePrefixBatch_sound prefixBatch13_checked)
    (show 0 ≤ 3100500 by decide) (show 3100500 ≤ 3350500 by decide)
  have h14 := h13.append (checkSievePrefixBatch_sound prefixBatch14_checked)
    (show 0 ≤ 3350500 by decide) (show 3350500 ≤ 3600500 by decide)
  have h15 := h14.append (checkSievePrefixBatch_sound prefixBatch15_checked)
    (show 0 ≤ 3600500 by decide) (show 3600500 ≤ 3850500 by decide)
  have h16 := h15.append (checkSievePrefixBatch_sound prefixBatch16_checked)
    (show 0 ≤ 3850500 by decide) (show 3850500 ≤ 4000000 by decide)
  intro row hr
  simpa only [SievePrefix.zero_add] using h16.rowExact row hr

/-- Every proposed block total equals its exact sum over the certified prime catalogue. -/
theorem finiteSieveTotals_exact :
    ∀ block totals, (block, totals) ∈ sieveMarginRecords →
      totals = block.totalsFrom finiteSievePrimeList := by
  intro block totals h
  exact checkBlockPrefixTotals_sound sieveBlockPrefixTotals_checked
    (requests_exact sievePrefixTrace_exact sieveBlockRequests_checked)
    (fun r hr => finiteSieveBlocks_all_geometric r.1 (List.of_mem_zip hr).1) (block, totals) h

end ErdosSelfridgeInterval
