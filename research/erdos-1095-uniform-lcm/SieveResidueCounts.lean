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

end ErdosSelfridgeInterval
