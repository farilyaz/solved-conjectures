import SieveMarginArithmetic
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ErdosSelfridgeInterval

private theorem cast_div_le_rounded {q d : Nat} (hd : 0 < d) :
    (q : ℚ) / (d : ℚ) ≤ (ceilingDiv q d : ℚ) := by
  apply (div_le_iff₀ (show (0 : ℚ) < (d : ℚ) by exact_mod_cast hd)).2
  exact_mod_cast (le_ceilingDiv_mul (n := q) hd)

private theorem sum_weight_le_rounded {bases : List Nat} {d : Nat → Nat}
    (positive : ∀ p ∈ bases, 0 < d p) :
    (bases.map fun p => (sieveScale : ℚ) / (d p : ℚ)).sum ≤
      ((bases.map fun p => ceilingDiv sieveScale (d p)).sum : ℚ) := by
  induction bases with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    exact add_le_add (cast_div_le_rounded (positive p List.mem_cons_self))
      (ih (fun q hq => positive q (List.mem_cons_of_mem _ hq)))

/-- The scaled sum of the retained and omitted upper density weights in the written proof. -/
def SieveBlock.scaledDensityBound (block : SieveBlock) (bases : List Nat) : ℚ :=
  let retained := block.retainedBases bases
  let omitted := block.omittedBases bases
  (block.upper : ℚ) * (retained.map fun p : Nat => (sieveScale : ℚ) / ((p * p : Nat) : ℚ)).sum +
    ((block.upper + 1 : Nat) : ℚ) * (omitted.map fun p : Nat => (sieveScale : ℚ) / (p : ℚ)).sum -
    (sieveScale : ℚ) * (omitted.length : ℚ)

/-- With exact input sums, the integer cap bounds the scaled rational density. -/
theorem scaledDensityBound_le_cap {block : SieveBlock} {bases : List Nat} {totals : SieveTotals}
    (positive : ∀ p ∈ bases, 0 < p)
    (hExact : totals = block.totalsFrom bases)
    (hNonnegative : sieveScale * totals.omittedCount ≤ block.densityNumerator totals) :
    block.scaledDensityBound bases ≤ (sieveScale : ℚ) * (block.densityCap totals : ℚ) := by
  have hRet :
      ((block.retainedBases bases).map fun p : Nat => (sieveScale : ℚ) / ((p * p : Nat) : ℚ)).sum ≤
        (totals.retainedSquares : ℚ) := by
    rw [hExact]
    exact sum_weight_le_rounded (d := fun p => p * p) fun p hp =>
      let hp' := positive p (List.mem_filter.mp hp).1
      Nat.mul_pos hp' hp'
  have hOmit :
      ((block.omittedBases bases).map fun p : Nat => (sieveScale : ℚ) / (p : ℚ)).sum ≤
        (totals.omittedInverse : ℚ) := by
    rw [hExact]
    exact sum_weight_le_rounded (d := id) fun p hp => positive p (List.mem_filter.mp hp).1
  have hcount : (block.omittedBases bases).length = totals.omittedCount := by
    rw [hExact]
    rfl
  have hscale : 0 < sieveScale := by decide
  have hcap : block.densityNumerator totals - sieveScale * totals.omittedCount ≤
      sieveScale * block.densityCap totals := by
    calc
      _ ≤ ceilingDiv (block.densityNumerator totals - sieveScale * totals.omittedCount)
        sieveScale * sieveScale := le_ceilingDiv_mul hscale
      _ ≤ block.densityCap totals * sieveScale :=
        Nat.mul_le_mul_right sieveScale (Nat.le_max_right _ _)
      _ = _ := Nat.mul_comm _ _
  unfold SieveBlock.scaledDensityBound
  dsimp only
  rw [hcount]
  calc
    _ ≤ (block.upper : ℚ) * totals.retainedSquares +
          ((block.upper + 1 : Nat) : ℚ) * totals.omittedInverse -
          (sieveScale : ℚ) * totals.omittedCount :=
      sub_le_sub_right
        (add_le_add (mul_le_mul_of_nonneg_left hRet (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hOmit (Nat.cast_nonneg _))) _
    _ = ((block.densityNumerator totals - sieveScale * totals.omittedCount : Nat) : ℚ) := by
      rw [Nat.cast_sub hNonnegative, SieveBlock.densityNumerator]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    _ ≤ _ := by exact_mod_cast hcap

end ErdosSelfridgeInterval
