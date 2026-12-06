import FiniteSievePrimeList
import FiniteSieveTotalsData

set_option autoImplicit false

namespace ErdosSelfridgeInterval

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
