import SieveMargins

set_option autoImplicit false

namespace ErdosSelfridgeInterval

def bitWidth (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

def SieveBlock.smallBases (block : SieveBlock) (bases : List Nat) : List Nat :=
  bases.filter fun p => decide (p ≤ block.cutoff)

def SieveBlock.omittedBases (block : SieveBlock) (bases : List Nat) : List Nat :=
  bases.filter fun p => decide (block.omittedAbove < p ∧ p ≤ block.lower)

def SieveBlock.retainedBases (block : SieveBlock) (bases : List Nat) : List Nat :=
  bases.filter fun p =>
    decide ((block.cutoff < p ∧ p ≤ block.omittedAbove) ∨
      (block.lower < p ∧ p ≤ block.upper))

/-- The five exact sums over a supplied list of bases. -/
def SieveBlock.totalsFrom (block : SieveBlock) (bases : List Nat) : SieveTotals :=
  let small := block.smallBases bases
  let omitted := block.omittedBases bases
  let retained := block.retainedBases bases
  ⟨(omitted.map Nat.log2).sum, (small.map fun p => bitWidth (p - 1)).sum,
    (retained.map fun p => ceilingDiv sieveScale (p * p)).sum,
    (omitted.map fun p => ceilingDiv sieveScale p).sum, omitted.length⟩

/-- The rounded reciprocal weight bounds the unrounded weight after multiplication. -/
theorem le_ceilingDiv_mul {n d : Nat} (hd : 0 < d) :
    n ≤ ceilingDiv n d * d := by
  unfold ceilingDiv
  have hmod := Nat.mod_lt (n + d - 1) hd
  have hdiv := Nat.mod_add_div (n + d - 1) d
  rw [Nat.mul_comm d] at hdiv
  omega

private theorem power_logSum_le_product {bases : List Nat}
    (positive : ∀ p ∈ bases, 0 < p) :
    2 ^ (bases.map Nat.log2).sum ≤ bases.prod := by
  induction bases with
  | nil => decide
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.pow_add]
    exact Nat.mul_le_mul
      (Nat.log2_self_le (Nat.ne_of_gt (positive p List.mem_cons_self)))
      (ih (fun q hq => positive q (List.mem_cons_of_mem _ hq)))

private theorem le_power_bitWidth_pred (p : Nat) : p ≤ 2 ^ bitWidth (p - 1) := by
  unfold bitWidth
  split
  next h =>
    change p ≤ 1
    omega
  next =>
    have h := Nat.lt_log2_self (n := p - 1)
    omega

private theorem product_le_power_widthSum (bases : List Nat) :
    bases.prod ≤ 2 ^ (bases.map fun p => bitWidth (p - 1)).sum := by
  induction bases with
  | nil => decide
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.pow_add]
    exact Nat.mul_le_mul (le_power_bitWidth_pred p) ih

/-- The bit sums give the funding inequality for the chosen power of two. -/
theorem dyadicFunding_le {block : SieveBlock} {bases : List Nat} {totals : SieveTotals}
    (hExact : totals = block.totalsFrom bases)
    (hNonnegative : totals.smallBits ≤ totals.omittedBits) :
    2 ^ totals.exponent * (block.smallBases bases).prod ≤ (block.omittedBases bases).prod := by
  have hlo : 2 ^ totals.omittedBits ≤ (block.omittedBases bases).prod := by
    rw [hExact]
    apply power_logSum_le_product
    intro p hp
    have hp' := (List.mem_filter.mp hp).2
    have h : block.omittedAbove < p ∧ p ≤ block.lower := of_decide_eq_true hp'
    omega
  have hhi : (block.smallBases bases).prod ≤ 2 ^ totals.smallBits := by
    rw [hExact]
    exact product_le_power_widthSum _
  calc
    2 ^ totals.exponent * (block.smallBases bases).prod ≤ 2 ^ totals.exponent * 2 ^ totals.smallBits :=
      Nat.mul_le_mul_left _ hhi
    _ = 2 ^ totals.omittedBits := by
      rw [← Nat.pow_add]
      unfold SieveTotals.exponent
      rw [Nat.sub_add_cancel hNonnegative]
    _ ≤ (block.omittedBases bases).prod := hlo

/-- Checked margins give funding and discrepancy bounds, conditional on exact input sums. -/
theorem finiteSieveBounds_of_exactTotals (bases : List Nat)
    (agreement : ∀ block totals, (block, totals) ∈ sieveMarginRecords →
      totals = block.totalsFrom bases)
    {k : Nat} (hlo : 100000 ≤ k) (hhi : k ≤ 4000000) :
    ∃ block totals, (block, totals) ∈ sieveMarginRecords ∧ block.Geometry ∧
      block.lower ≤ k ∧ k ≤ block.upper ∧
      2 ^ totals.exponent * (block.smallBases bases).prod ≤ (block.omittedBases bases).prod ∧
      2 * k ^ (2 * (6 * block.densityCap totals - 1)) *
        2 ^ (3 * block.densityCap totals + 2) ≤ 2 ^ totals.exponent := by
  obtain ⟨block, totals, hrecord, hgeometry, ha, hb, margin⟩ := proposedSieveMargins_cover hlo hhi
  refine ⟨block, totals, hrecord, hgeometry, ha, hb,
    dyadicFunding_le (agreement block totals hrecord) margin.1, ?_⟩
  apply scaledSieveDiscrepancy_le hb
  exact Nat.le_trans (Nat.le_add_right ..) margin.2.2

end ErdosSelfridgeInterval
