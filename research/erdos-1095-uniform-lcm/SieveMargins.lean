import SieveBlockGeometry
import Lean.Elab.Term

set_option autoImplicit false

namespace ErdosSelfridgeInterval

/-- The five prime-dependent quantities used by the finite margin calculation. -/
structure SieveTotals where
  omittedBits : Nat
  smallBits : Nat
  retainedSquares : Nat
  omittedInverse : Nat
  omittedCount : Nat
  deriving Lean.ToExpr, DecidableEq

def sieveScale : Nat := 2 ^ 48

def ceilingDiv (n d : Nat) : Nat := (n + d - 1) / d

def SieveTotals.exponent (totals : SieveTotals) : Nat :=
  totals.omittedBits - totals.smallBits

def SieveBlock.densityNumerator (block : SieveBlock) (totals : SieveTotals) : Nat :=
  block.upper * totals.retainedSquares + (block.upper + 1) * totals.omittedInverse

def SieveBlock.densityCap (block : SieveBlock) (totals : SieveTotals) : Nat :=
  max 1 (ceilingDiv
    (block.densityNumerator totals - sieveScale * totals.omittedCount) sieveScale)

def SieveBlock.marginThreshold (block : SieveBlock) (totals : SieveTotals) : Nat :=
  let m := block.densityCap totals
  let r := 6 * m - 1
  2 * r * (block.upper.log2 + 1) + 3 * m + 3

/-- The signed differences in the Python formula are nonnegative and have the stated margin. -/
def SieveBlock.HasMargin (block : SieveBlock) (totals : SieveTotals) (margin : Nat) : Prop :=
  totals.smallBits ≤ totals.omittedBits ∧
    sieveScale * totals.omittedCount ≤ block.densityNumerator totals ∧
    block.marginThreshold totals + margin ≤ totals.exponent

instance (block : SieveBlock) (totals : SieveTotals) (margin : Nat) :
    Decidable (block.HasMargin totals margin) := by
  unfold SieveBlock.HasMargin
  infer_instance

open Lean Elab Term in
/-- Read proposed prime totals. The kernel checks the arithmetic using these inputs. -/
local elab "readProposedSieveTotals" : term => do
  let file : System.FilePath := ⟨← getFileName⟩
  let some directory := file.parent
    | throwError "cannot locate the finite-sieve verifier"
  let proc ← IO.Process.output {
    cmd := "python3"
    args := #["bridge.py", "--emit-block-totals"]
    cwd := some directory
  }
  if proc.exitCode != 0 then
    throwError "bridge.py failed: {proc.stderr}"
  let lines := proc.stdout.trimAscii.toString.splitOn "\n"
  let totals ← lines.mapM fun line => do
    let some [a, b, c, d, e] := (line.splitOn " ").mapM String.toNat?
      | throwError "invalid block totals: {line}"
    return (⟨a, b, c, d, e⟩ : SieveTotals)
  return toExpr totals

set_option maxRecDepth 65536 in
noncomputable def proposedSieveTotals : List SieveTotals := readProposedSieveTotals

/-- Proposed totals paired with the blocks of the already checked schedule. -/
noncomputable def sieveMarginRecords : List (SieveBlock × SieveTotals) :=
  finiteSieveBlocks.zip proposedSieveTotals

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem sieveMargins_checked :
    finiteSieveBlocks.length = proposedSieveTotals.length ∧
    sieveMarginRecords.all (fun (block, totals) => decide (block.HasMargin totals 463)) = true ∧
    sieveMarginRecords.any
      (fun (block, totals) => block.marginThreshold totals + 463 == totals.exponent) = true := by
  decide +kernel

theorem proposedSieveMargins_atLeast463 {block : SieveBlock} {totals : SieveTotals}
    (h : (block, totals) ∈ sieveMarginRecords) : block.HasMargin totals 463 :=
  of_decide_eq_true (List.all_eq_true.mp sieveMargins_checked.2.1 (block, totals) h)

theorem proposedSieveMargins_attain463 :
    ∃ record ∈ sieveMarginRecords, record.1.marginThreshold record.2 + 463 = record.2.exponent := by
  obtain ⟨record, hmem, h⟩ := List.any_eq_true.mp sieveMargins_checked.2.2
  exact ⟨record, hmem, beq_iff_eq.mp h⟩

private theorem mem_zip_of_mem_left {α β : Type} {left : List α} {right : List β}
    (hlen : left.length = right.length) {a : α} (ha : a ∈ left) :
    ∃ b, (a, b) ∈ left.zip right := by
  induction left generalizing right with
  | nil => simp at ha
  | cons x xs ih =>
    cases right with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨y, List.mem_cons_self⟩
      · obtain ⟨b, hb⟩ := ih hlen h
        exact ⟨b, List.mem_cons_of_mem _ hb⟩

/-- Every index in the finite bridge has a geometrically valid block with a checked margin. -/
theorem proposedSieveMargins_cover {k : Nat} (hlo : 100000 ≤ k) (hhi : k ≤ 4000000) :
    ∃ block totals, (block, totals) ∈ sieveMarginRecords ∧ block.Geometry ∧
      block.lower ≤ k ∧ k ≤ block.upper ∧ block.HasMargin totals 463 := by
  obtain ⟨block, hmem, hgeom, ha, hb⟩ := finiteSieveBlocks_cover hlo hhi
  obtain ⟨totals, hrecord⟩ := mem_zip_of_mem_left sieveMargins_checked.1 hmem
  exact ⟨block, totals, hrecord, hgeom, ha, hb, proposedSieveMargins_atLeast463 hrecord⟩

end ErdosSelfridgeInterval
