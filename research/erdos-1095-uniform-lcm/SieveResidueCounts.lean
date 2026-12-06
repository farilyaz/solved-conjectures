import Init

set_option autoImplicit false

namespace ErdosSelfridgeInterval

/-- Number of terms in a single residue class among the first `T` naturals starting at zero. -/
def residueCount (m r : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => residueCount m r t + if t % m = r then 1 else 0

/-- Number of terms in a single residue class in the multiplier interval from 1 through `T`. -/
def positiveResidueCount (m r : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => positiveResidueCount m r t + if (t + 1) % m = r then 1 else 0

private theorem succ_mod_step (m t : Nat) :
    (t + 1) % m = (t % m + 1) % m := by
  have ht : t + 1 = (t % m + 1) + m * (t / m) := by
    have := Nat.mod_add_div t m
    omega
  exact (congrArg (fun x => x % m) ht).trans (Nat.add_mul_mod_self_left _ _ _)

private theorem succ_div_step {m : Nat} (hm : 0 < m) (t : Nat) :
    (t + 1) / m = (t % m + 1) / m + t / m := by
  have ht : t + 1 = (t % m + 1) + m * (t / m) := by
    have := Nat.mod_add_div t m
    omega
  exact (congrArg (fun x => x / m) ht).trans (Nat.add_mul_div_left _ _ hm)

/-- Each complete period contributes one hit and the last partial period contributes at most one. -/
theorem residueCount_eq {m r : Nat} (hm : 0 < m) (hr : r < m) (t : Nat) :
    residueCount m r t = t / m + if r < t % m then 1 else 0 := by
  induction t with
  | zero => simp [residueCount]
  | succ t ih =>
    change residueCount m r t + (if t % m = r then 1 else 0) =
      (t + 1) / m + (if r < (t + 1) % m then 1 else 0)
    rw [ih, succ_div_step hm t, succ_mod_step m t]
    have hlt := Nat.mod_lt t hm
    by_cases hsmall : t % m + 1 < m
    · rw [Nat.div_eq_of_lt hsmall, Nat.mod_eq_of_lt hsmall, Nat.zero_add]
      split <;> split <;> split <;> omega
    · have hw : t % m + 1 = m := by omega
      rw [hw, Nat.div_self hm, Nat.mod_self]
      simp only [Nat.not_lt_zero, ite_false, Nat.add_zero]
      split <;> split <;> omega

private theorem successor_residue_iff {m r : Nat} (hm : 0 < m) (hr : r < m) (t : Nat) :
    (t + 1) % m = r ↔ t % m = (if r = 0 then m - 1 else r - 1) := by
  rw [succ_mod_step]
  have hlt := Nat.mod_lt t hm
  by_cases hsmall : t % m + 1 < m
  · rw [Nat.mod_eq_of_lt hsmall]
    split <;> omega
  · have hw : t % m + 1 = m := by omega
    rw [hw, Nat.mod_self]
    split <;> omega

theorem positiveResidueCount_eq {m r : Nat} (hm : 0 < m) (hr : r < m) (t : Nat) :
    positiveResidueCount m r t =
      t / m + if (if r = 0 then m - 1 else r - 1) < t % m then 1 else 0 := by
  let rotated := if r = 0 then m - 1 else r - 1
  have hrot : rotated < m := by
    unfold rotated
    split <;> omega
  have hcount : positiveResidueCount m r t = residueCount m rotated t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [positiveResidueCount, residueCount, ih, successor_residue_iff hm hr, rotated]
  rw [hcount, residueCount_eq hm hrot]

/-- The count of a single residue class differs from the expected count by at most
one, stated as integer inequalities after clearing the denominator. -/
theorem positiveResidueCount_discrepancy {m r : Nat} (hm : 0 < m) (hr : r < m) (t : Nat) :
    t ≤ m * (positiveResidueCount m r t + 1) ∧
      m * positiveResidueCount m r t ≤ t + m := by
  rw [positiveResidueCount_eq hm hr]
  have hrec := Nat.mod_add_div t m
  have hmod := Nat.mod_lt t hm
  let rotated := if r = 0 then m - 1 else r - 1
  change t ≤ m * (t / m + (if rotated < t % m then 1 else 0) + 1) ∧
    m * (t / m + (if rotated < t % m then 1 else 0)) ≤ t + m
  by_cases h : rotated < t % m <;> simp [h, Nat.mul_add] <;> omega

/-- One congruence class in the representation of a bad-multiplier intersection. -/
structure SieveResidueClass where
  modulus : Nat
  residue : Nat

def SieveResidueClass.contains (c : SieveResidueClass) (t : Nat) : Bool :=
  t % c.modulus == c.residue

def SieveResidueClass.count (c : SieveResidueClass) (t : Nat) : Nat :=
  positiveResidueCount c.modulus c.residue t

/-- Number of positive multipliers through `t` lying in at least one listed class. -/
def residueUnionCount (classes : List SieveResidueClass) : Nat → Nat
  | 0 => 0
  | t + 1 => residueUnionCount classes t + if classes.any (·.contains (t + 1)) then 1 else 0

private theorem indicator_sum_eq_any (classes : List SieveResidueClass) (t : Nat)
    (disjoint : classes.Pairwise (fun a b => a.contains t = true → b.contains t = false)) :
    (classes.map (fun c => if c.contains t then 1 else 0)).sum =
      if classes.any (·.contains t) then 1 else 0 := by
  induction classes with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp disjoint
    simp only [List.map_cons, List.sum_cons, List.any_cons, ih hrest]
    by_cases hc : c.contains t = true
    · have hnone : rest.any (·.contains t) = false :=
        List.any_eq_false.mpr fun d hd => by simp [hfirst d hd hc]
      simp [hc, hnone]
    · have hf : c.contains t = false := Bool.eq_false_iff.mpr hc
      simp [hf]

private theorem residueClassSum_zero (classes : List SieveResidueClass) :
    (classes.map (·.count 0)).sum = 0 := by
  induction classes with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, SieveResidueClass.count,
      positiveResidueCount, Nat.zero_add] at ih ⊢
    exact ih

private theorem residueClassSum_succ (classes : List SieveResidueClass) (t : Nat) :
    (classes.map (·.count (t + 1))).sum =
      (classes.map (·.count t)).sum +
      (classes.map (fun c => if c.contains (t + 1) then 1 else 0)).sum := by
  induction classes with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp [SieveResidueClass.count, positiveResidueCount, SieveResidueClass.contains,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem residueUnionCount_eq_sum (classes : List SieveResidueClass)
    (disjoint : classes.Pairwise
      (fun a b => ∀ t, a.contains t = true → b.contains t = false)) (t : Nat) :
    residueUnionCount classes t = (classes.map (·.count t)).sum := by
  induction t with
  | zero => exact (residueClassSum_zero classes).symm
  | succ t ih =>
    rw [residueClassSum_succ, indicator_sum_eq_any classes (t + 1)
      (disjoint.imp fun h => h (t + 1)), ← ih]
    rfl

private theorem residueClass_scaled_discrepancy (c : SieveResidueClass) {period : Nat}
    (valid : 0 < c.modulus ∧ c.residue < c.modulus ∧ c.modulus ∣ period) (t : Nat) :
    t * (period / c.modulus) ≤ period * (c.count t + 1) ∧
      period * c.count t ≤ t * (period / c.modulus) + period := by
  obtain ⟨hm, hr, hd⟩ := valid
  have hperiod : (period / c.modulus) * c.modulus = period := Nat.div_mul_cancel hd
  obtain ⟨hlo, hhi⟩ := positiveResidueCount_discrepancy hm hr t
  constructor
  · have h := Nat.mul_le_mul_left (period / c.modulus) hlo
    rwa [← Nat.mul_assoc, hperiod, Nat.mul_comm (period / c.modulus) t] at h
  · have h := Nat.mul_le_mul_left (period / c.modulus) hhi
    rwa [← Nat.mul_assoc, hperiod, Nat.mul_add, hperiod, Nat.mul_comm (period / c.modulus) t] at h

/-- A disjoint union incurs at most one count of error per class, after clearing
the denominator of its expected count using a common period. -/
theorem residueUnionCount_discrepancy (classes : List SieveResidueClass) (period t : Nat)
    (valid : ∀ c ∈ classes, 0 < c.modulus ∧ c.residue < c.modulus ∧ c.modulus ∣ period)
    (disjoint : classes.Pairwise
      (fun a b => ∀ u, a.contains u = true → b.contains u = false)) :
    let expected := t * (classes.map (fun c => period / c.modulus)).sum
    expected ≤ period * (residueUnionCount classes t + classes.length) ∧
      period * residueUnionCount classes t ≤ expected + period * classes.length := by
  dsimp only
  rw [residueUnionCount_eq_sum classes disjoint]
  clear disjoint
  induction classes with
  | nil => simp
  | cons c rest ih =>
    obtain ⟨hlo, hhi⟩ := residueClass_scaled_discrepancy c (valid c List.mem_cons_self) t
    obtain ⟨hrestLo, hrestHi⟩ := ih (fun d hd => valid d (List.mem_cons_of_mem _ hd))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add] at hlo hhi hrestLo hrestHi ⊢
    omega

end ErdosSelfridgeInterval
