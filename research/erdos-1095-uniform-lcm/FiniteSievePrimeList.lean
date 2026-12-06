import SievePrimeWindowsSoundness
import SieveWindows01
import SieveWindows02
import SieveWindows03
import SieveWindows04
import SieveWindows05
import SieveWindows06
import SieveWindows07
import SieveWindows08
import SieveWindows09
import SieveWindows10
import SieveWindows11
import SieveWindows12
import SieveWindows13
import SieveWindows14
import SieveWindows15
import SieveWindows16

set_option autoImplicit false
set_option maxRecDepth 131072

namespace ErdosSelfridgeInterval

private def ExactPrimeInterval (lo hi : Nat) (ps : List Nat) : Prop :=
  ps.Nodup ∧ ∀ p : Nat, p ∈ ps ↔ p.Prime ∧ lo ≤ p ∧ p < hi

private theorem exactPrimeInterval_append {lo mid hi : Nat} {left right : List Nat}
    (hl : ExactPrimeInterval lo mid left) (hr : ExactPrimeInterval mid hi right)
    (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    ExactPrimeInterval lo hi (left ++ right) := by
  constructor
  · refine List.nodup_append.mpr ⟨hl.1, hr.1, ?_⟩
    intro a ha b hb heq
    have ha' := (hl.2 a).mp ha
    have hb' := (hr.2 b).mp hb
    omega
  · intro p
    rw [List.mem_append, hl.2 p, hr.2 p]
    constructor
    · rintro (⟨hp, ha, hb⟩ | ⟨hp, ha, hb⟩) <;> exact ⟨hp, by omega, by omega⟩
    · rintro ⟨hp, ha, hb⟩
      by_cases hmid : p < mid
      · exact Or.inl ⟨hp, ha, hmid⟩
      · exact Or.inr ⟨hp, by omega, hb⟩

private theorem exactPrimeInterval_checked {lo hi : Nat} {windows : List SievePrimeWindow}
    (h : checkPrimeWindows hi lo windows = true)
    (hlo : 2001 ≤ lo) (hhi : hi ≤ 4000001) :
    ExactPrimeInterval lo hi (primeWindowValues windows) :=
  checkPrimeWindows_sound h hlo hhi

private theorem firstBlockPrimeList_interval :
    ExactPrimeInterval 2 100501 firstBlockPrimeList := by
  refine ⟨firstBlockPrimeList_exact.1, ?_⟩
  intro p
  rw [firstBlockPrimeList_exact.2 p]
  constructor
  · rintro ⟨hp, hb⟩
    exact ⟨hp, hp.two_le, by omega⟩
  · rintro ⟨hp, _, hb⟩
    exact ⟨hp, by omega⟩

/-- The duplicate-free prime catalogue for the entire finite sieve. -/
noncomputable def finiteSievePrimeList : List Nat :=
  firstBlockPrimeList ++
    primeWindowValues sieveWindows01 ++
    primeWindowValues sieveWindows02 ++
    primeWindowValues sieveWindows03 ++
    primeWindowValues sieveWindows04 ++
    primeWindowValues sieveWindows05 ++
    primeWindowValues sieveWindows06 ++
    primeWindowValues sieveWindows07 ++
    primeWindowValues sieveWindows08 ++
    primeWindowValues sieveWindows09 ++
    primeWindowValues sieveWindows10 ++
    primeWindowValues sieveWindows11 ++
    primeWindowValues sieveWindows12 ++
    primeWindowValues sieveWindows13 ++
    primeWindowValues sieveWindows14 ++
    primeWindowValues sieveWindows15 ++
    primeWindowValues sieveWindows16

theorem finiteSievePrimeList_exact :
    finiteSievePrimeList.Nodup ∧
      ∀ p : Nat, p ∈ finiteSievePrimeList ↔ p.Prime ∧ p ≤ 4000000 := by
  have h : ExactPrimeInterval 2 4000001 finiteSievePrimeList := by
    unfold finiteSievePrimeList
    refine exactPrimeInterval_append (mid := 3850501) ?_
      (exactPrimeInterval_checked sieveWindows16_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 3600501) ?_
      (exactPrimeInterval_checked sieveWindows15_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 3350501) ?_
      (exactPrimeInterval_checked sieveWindows14_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 3100501) ?_
      (exactPrimeInterval_checked sieveWindows13_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 2850501) ?_
      (exactPrimeInterval_checked sieveWindows12_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 2600501) ?_
      (exactPrimeInterval_checked sieveWindows11_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 2350501) ?_
      (exactPrimeInterval_checked sieveWindows10_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 2100501) ?_
      (exactPrimeInterval_checked sieveWindows09_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 1850501) ?_
      (exactPrimeInterval_checked sieveWindows08_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 1600501) ?_
      (exactPrimeInterval_checked sieveWindows07_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 1350501) ?_
      (exactPrimeInterval_checked sieveWindows06_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 1100501) ?_
      (exactPrimeInterval_checked sieveWindows05_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 850501) ?_
      (exactPrimeInterval_checked sieveWindows04_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 600501) ?_
      (exactPrimeInterval_checked sieveWindows03_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 350501) ?_
      (exactPrimeInterval_checked sieveWindows02_checked (by decide) (by decide))
      (by decide) (by decide)
    refine exactPrimeInterval_append (mid := 100501) ?_
      (exactPrimeInterval_checked sieveWindows01_checked (by decide) (by decide))
      (by decide) (by decide)
    exact firstBlockPrimeList_interval

  refine ⟨h.1, ?_⟩
  intro p
  rw [h.2 p]
  constructor
  · rintro ⟨hp, _, hb⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hb⟩
    exact ⟨hp, hp.two_le, by omega⟩

end ErdosSelfridgeInterval
