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
  rows : List SievePrefixRow
  inputs : List SieveBlockPrefixes
  deriving Lean.ToExpr

open Lean Elab Term in
/-- Propose the prefix rows and the four values requested by each block. -/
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
  let atCutoff (cutoff : Nat) : TermElabM SievePrefix := do
    let some row := table.find? (fun row => row.cutoff == cutoff)
      | throwError "missing prefix at cutoff {cutoff}"
    return row.totals
  let inputs : List SieveBlockPrefixes ← finiteSieveBlocks.mapM fun block => do
    return ⟨← atCutoff block.cutoff, ← atCutoff block.omittedAbove,
      ← atCutoff block.lower, ← atCutoff block.upper⟩
  return toExpr (⟨rows, inputs⟩ : SievePrefixProposal)

set_option maxRecDepth 131072 in
private noncomputable def sievePrefixProposal : SievePrefixProposal := readSievePrefixProposal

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
    (trace : checkSievePrefixTrace 0 SievePrefix.zero ps rows = true)
    (checked : ∀ kind, checkRequests (columnRequests kind records inputs)
      (rows.map (fun r => (r.cutoff, r.totals))) = true) :
    ∀ r ∈ blockRequests records inputs, r.2 = sievePrefix ps r.1 := by
  intro r hr
  obtain ⟨kind, hk⟩ := blockRequests_mem_column hr
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (checkRequests_sound (checked kind) hk)
  exact checkSievePrefixTrace_sound trace row hrow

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
      (sievePrefixProposal.rows.map (fun r => (r.cutoff, r.totals))) = true := by
  cases kind <;> decide +kernel

set_option maxRecDepth 524288 in
set_option maxHeartbeats 0 in
private theorem sievePrefixTrace_checked :
    checkSievePrefixTrace 0 SievePrefix.zero finiteSievePrimeList sievePrefixProposal.rows = true := by
  decide +kernel

/-- Every proposed block total equals its exact sum over the certified prime catalogue. -/
theorem finiteSieveTotals_exact :
    ∀ block totals, (block, totals) ∈ sieveMarginRecords →
      totals = block.totalsFrom finiteSievePrimeList := by
  intro block totals h
  exact checkBlockPrefixTotals_sound sieveBlockPrefixTotals_checked
    (requests_exact sievePrefixTrace_checked sieveBlockRequests_checked)
    (fun r hr => finiteSieveBlocks_all_geometric r.1 (List.of_mem_zip hr).1) (block, totals) h

end ErdosSelfridgeInterval
