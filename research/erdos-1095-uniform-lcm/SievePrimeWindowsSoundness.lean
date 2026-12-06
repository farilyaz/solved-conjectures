import SievePrimeWindowsData
import SieveDensityCap
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Nodup

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval

private theorem mem_range_from_two {p bound : Nat} :
    p ∈ List.range' 2 (bound - 1) ↔ 2 ≤ p ∧ p ≤ bound := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, heq⟩
    simp only [Nat.one_mul] at heq
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨p - 2, by omega, ?_⟩
    simp only [Nat.one_mul]
    omega

private theorem mem_trial_range {p : Nat} :
    p ∈ List.range' 2 1999 ↔ 2 ≤ p ∧ p ≤ 2000 :=
  mem_range_from_two (bound := 2000)

private theorem trialDivisors_exact :
    sieveTrialDivisors = (List.range' 2 1999).filter (fun p => decide p.Prime) := by
  rw [sieveTrialDivisors_eq]
  apply List.filter_congr
  intro p hp
  have hlo := (mem_trial_range.mp hp).1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, bne_iff_ne, decide_eq_true_eq]
  rw [Nat.prime_def_le_sqrt]
  constructor
  · intro h
    refine ⟨hlo, fun d hd hs hdiv => ?_⟩
    exact h d (mem_range_from_two.mpr ⟨hd, hs⟩) ((Nat.dvd_iff_mod_eq_zero).mp hdiv)
  · rintro ⟨_, h⟩ d hd hmod
    have ⟨hl, hh⟩ := mem_range_from_two.mp hd
    exact h d hl hh ((Nat.dvd_iff_mod_eq_zero).mpr hmod)

private theorem trialDivisor_bounds {p : Nat} (hp : p ∈ sieveTrialDivisors) :
    p.Prime ∧ p ≤ 2000 := by
  rw [trialDivisors_exact] at hp
  have h := List.mem_filter.mp hp
  exact ⟨of_decide_eq_true h.2, (mem_trial_range.mp h.1).2⟩

private theorem trialDivisors_complete {p : Nat} (hp : p.Prime) (hbound : p ≤ 2000) :
    p ∈ sieveTrialDivisors := by
  rw [trialDivisors_exact]
  exact List.mem_filter.mpr ⟨mem_trial_range.mpr ⟨hp.two_le, hbound⟩, decide_eq_true hp⟩

private theorem trialDivisors_nodup : sieveTrialDivisors.Nodup := by
  rw [trialDivisors_exact]
  exact List.Nodup.filter _ (List.nodup_range' 1)

private theorem window_bit_false_iff_prime {start width i : Nat}
    (hstart : 2001 ≤ start) (hstop : start + width ≤ 4000001) (hi : i < width) :
    (windowCompositeMask sieveTrialDivisors start width).testBit i = false ↔
      (start + i).Prime := by
  have hbits := windowCompositeMask_spec (divisors := sieveTrialDivisors)
    (start := start) (width := width) (fun _ hp => (trialDivisor_bounds hp).1.pos) hi
  constructor
  · intro hfalse
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hsmall hdiv
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hqle : q ≤ d := Nat.le_of_dvd (by omega) hqd
    have hsqrt : (start + i).sqrt ≤ 2000 := by
      have hm : start + i ≤ 4000000 := by omega
      apply Nat.lt_succ_iff.mp
      exact Nat.sqrt_lt.mpr (Nat.lt_of_le_of_lt hm (by decide))
    have hmem : q ∈ sieveTrialDivisors :=
      trialDivisors_complete hq (hqle.trans (hsmall.trans hsqrt))
    have htrue := hbits.mpr ⟨q, hmem, hqd.trans hdiv⟩
    rw [hfalse] at htrue
    contradiction
  · intro hp
    apply Bool.eq_false_iff.mpr
    intro htrue
    obtain ⟨d, hd, hdiv⟩ := hbits.mp htrue
    have ⟨hprime, hle⟩ := trialDivisor_bounds hd
    have htwo := hprime.two_le
    rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

theorem windowPrimeValues_exact {mask start width p : Nat}
    (hmask : mask = windowCompositeMask sieveTrialDivisors start width)
    (hstart : 2001 ≤ start) (hstop : start + width ≤ 4000001) :
    p ∈ windowPrimeValues mask start width ↔ p.Prime ∧ start ≤ p ∧ p < start + width := by
  subst mask
  simp only [windowPrimeValues, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨i, ⟨hi, hbit⟩, rfl⟩
    exact ⟨(window_bit_false_iff_prime hstart hstop hi).mp hbit, by omega, by omega⟩
  · rintro ⟨hp, hlo, hhi⟩
    let i := p - start
    have heq : start + i = p := by dsimp [i]; omega
    have hi : i < width := by omega
    refine ⟨i, ⟨hi, (window_bit_false_iff_prime hstart hstop hi).mpr ?_⟩, heq⟩
    rwa [heq]

private theorem windowPrimeValues_nodup (mask start width : Nat) :
    (windowPrimeValues mask start width).Nodup :=
  List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) (List.Nodup.filter _ List.nodup_range)

/-- Checked contiguous windows contain exactly their primes, with no duplicates. -/
theorem checkPrimeWindows_sound {start stop : Nat} {windows : List SievePrimeWindow}
    (h : checkPrimeWindows stop start windows = true)
    (hstart : 2001 ≤ start) (hstop : stop ≤ 4000001) :
    (primeWindowValues windows).Nodup ∧
      ∀ p : Nat, p ∈ primeWindowValues windows ↔ p.Prime ∧ start ≤ p ∧ p < stop := by
  induction windows generalizing start with
  | nil =>
    have heq : start = stop := by simpa [checkPrimeWindows] using h
    refine ⟨by simp [primeWindowValues], ?_⟩
    intro p
    simp only [primeWindowValues, List.flatMap_nil, List.not_mem_nil, false_iff]
    omega
  | cons row rest ih =>
    simp only [checkPrimeWindows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hend := h.1.1.1.2
    have hrow (p : Nat) : p ∈ row.candidates ↔
        p.Prime ∧ start ≤ p ∧ p < start + row.width := by
      rw [h.1.2]
      exact windowPrimeValues_exact h.1.1.2 hstart (hend.trans hstop)
    have hrest := ih h.2 (by omega)
    change (row.candidates ++ primeWindowValues rest).Nodup ∧
      ∀ p : Nat, p ∈ row.candidates ++ primeWindowValues rest ↔ p.Prime ∧ start ≤ p ∧ p < stop
    constructor
    · apply List.nodup_append.mpr
      refine ⟨?_, hrest.1, ?_⟩
      · rw [h.1.2]
        exact windowPrimeValues_nodup _ _ _
      · intro a ha b hb heq
        have hl := (hrow a).mp ha
        have hh := (hrest.2 b).mp hb
        omega
    · intro p
      rw [List.mem_append, hrow p, hrest.2 p]
      constructor
      · rintro (⟨hp, ha, hb⟩ | ⟨hp, ha, hb⟩) <;> exact ⟨hp, by omega, by omega⟩
      · rintro ⟨hp, ha, hb⟩
        by_cases hk : p < start + row.width
        · exact Or.inl ⟨hp, ha, hk⟩
        · exact Or.inr ⟨hp, by omega, hb⟩

/-- The first bridge block uses precisely the primes up to 100500. -/
theorem firstBlockPrimeList_exact :
    firstBlockPrimeList.Nodup ∧
      ∀ p : Nat, p ∈ firstBlockPrimeList ↔ p.Prime ∧ p ≤ 100500 := by
  have hlarge := checkPrimeWindows_sound firstSieveWindows_checked (by decide) (by decide)
  unfold firstBlockPrimeList
  constructor
  · refine List.nodup_append.mpr ⟨trialDivisors_nodup, hlarge.1, ?_⟩
    intro a ha b hb heq
    have hl := (trialDivisor_bounds ha).2
    have hh := (hlarge.2 b).mp hb
    omega
  · intro p
    rw [List.mem_append, hlarge.2 p]
    constructor
    · rintro (hp | ⟨hp, ha, hb⟩)
      · exact ⟨(trialDivisor_bounds hp).1, by have := (trialDivisor_bounds hp).2; omega⟩
      · exact ⟨hp, by omega⟩
    · rintro ⟨hp, hle⟩
      by_cases hsmall : p ≤ 2000
      · exact Or.inl (trialDivisors_complete hp hsmall)
      · exact Or.inr ⟨hp, by omega, by omega⟩

noncomputable def firstSieveTotals : SieveTotals :=
  firstSieveBlock.totalsFrom firstBlockPrimeList

private theorem zip_head_mem {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : xs.head? = some x) (hy : ys.head? = some y) : (x, y) ∈ xs.zip ys := by
  cases xs with
  | nil => simp at hx
  | cons a restA =>
    cases ys with
    | nil => simp at hy
    | cons b restB =>
      simp only [List.head?_cons, Option.some.injEq] at hx hy
      subst x
      subst y
      exact List.mem_cons_self

theorem firstSieveBlock_margin : firstSieveBlock.HasMargin firstSieveTotals 463 := by
  apply proposedSieveMargins_atLeast463
  exact zip_head_mem (show finiteSieveBlocks.head? = some firstSieveBlock by rfl)
    firstBlock_exactTotals

set_option exponentiation.threshold 8192 in
/-- Funding and density bounds for the first bridge block, with its prime sums certified. -/
theorem firstSieveBlock_funding_and_density :
    2 ^ firstSieveTotals.exponent * (firstSieveBlock.smallBases firstBlockPrimeList).prod ≤
      (firstSieveBlock.omittedBases firstBlockPrimeList).prod ∧
    firstSieveBlock.scaledDensityBound firstBlockPrimeList ≤
      (sieveScale : ℚ) * (firstSieveBlock.densityCap firstSieveTotals : ℚ) := by
  refine ⟨?_, ?_⟩
  · exact dyadicFunding_le (block := firstSieveBlock) (bases := firstBlockPrimeList)
      (totals := firstSieveTotals) rfl firstSieveBlock_margin.1
  · exact scaledDensityBound_le_cap (block := firstSieveBlock) (bases := firstBlockPrimeList)
      (totals := firstSieveTotals)
      (fun p hp => ((firstBlockPrimeList_exact.2 p).mp hp).1.pos) rfl firstSieveBlock_margin.2.1

end ErdosSelfridgeInterval
