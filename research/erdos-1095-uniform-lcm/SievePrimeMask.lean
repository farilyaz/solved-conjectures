import Init.Data.Nat.Bitwise.Lemmas

set_option autoImplicit false

namespace ErdosSelfridgeInterval

/-- Bits at offsets `0, d, ..., (2^depth - 1) * d`, built by doubling. -/
def multipleMask (d : Nat) : Nat → Nat
  | 0 => 1
  | depth + 1 =>
    let lower := multipleMask d depth
    lower ||| (lower <<< (d * 2 ^ depth))

private theorem multipleMask_spec {d : Nat} (hd : 0 < d) (depth i : Nat) :
    (multipleMask d depth).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ depth := by
  induction depth generalizing i with
  | zero =>
    simp only [multipleMask, Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.pow_zero, Nat.mul_one]
    constructor
    · intro hi
      subst i
      exact ⟨Nat.dvd_zero _, hd⟩
    · exact fun ⟨hdiv, hlt⟩ => Nat.eq_zero_of_dvd_of_lt hdiv hlt
  | succ depth ih =>
    simp only [multipleMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih]
    have hdouble : d * 2 ^ (depth + 1) = d * 2 ^ depth + d * 2 ^ depth := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [hdouble]
    have hdvd : d ∣ d * 2 ^ depth := Nat.dvd_mul_right _ _
    constructor
    · rintro (⟨hi, hlt⟩ | ⟨hge, hsub, hlt⟩)
      · exact ⟨hi, by omega⟩
      · exact ⟨(Nat.dvd_sub_iff_left hge hdvd).mp hsub, by omega⟩
    · intro ⟨hi, hlt⟩
      by_cases hlow : i < d * 2 ^ depth
      · exact Or.inl ⟨hi, hlow⟩
      · exact Or.inr ⟨by omega, Nat.dvd_sub hi hdvd, by omega⟩

/-- Mark the multiples of `d` in a window starting at `start`. -/
def windowMultipleMask (d start width : Nat) : Nat :=
  multipleMask d ((width / d + 2).log2 + 1) >>> (start % d)

theorem windowMultipleMask_spec {d start width i : Nat} (hd : 0 < d) (hi : i < width) :
    (windowMultipleMask d start width).testBit i = true ↔ d ∣ start + i := by
  unfold windowMultipleMask
  rw [Nat.testBit_shiftRight, multipleMask_spec hd]
  have hrem := Nat.mod_lt start hd
  have hwrem := Nat.mod_lt width hd
  have hw := Nat.mod_add_div width d
  have hshort : i + start % d < d * (width / d + 2) := by
    rw [Nat.mul_add, Nat.mul_two]
    omega
  have hlong : i + start % d < d * 2 ^ ((width / d + 2).log2 + 1) :=
    Nat.lt_of_lt_of_le hshort (Nat.mul_le_mul_left d (Nat.le_of_lt Nat.lt_log2_self))
  rw [and_iff_left (show start % d + i < d * 2 ^ ((width / d + 2).log2 + 1) by omega)]
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [Nat.mod_add_mod]

/-- Composite marks from the union of a list of trial-divisor masks. -/
def windowCompositeMask (divisors : List Nat) (start width : Nat) : Nat :=
  divisors.foldr (fun d tail => windowMultipleMask d start width ||| tail) 0

theorem windowCompositeMask_spec {divisors : List Nat} {start width i : Nat}
    (hp : ∀ d ∈ divisors, 0 < d) (hi : i < width) :
    (windowCompositeMask divisors start width).testBit i = true ↔
      ∃ d ∈ divisors, d ∣ start + i := by
  induction divisors with
  | nil => simp [windowCompositeMask]
  | cons d rest ih =>
    simp only [windowCompositeMask, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rw [windowMultipleMask_spec (hp d List.mem_cons_self) hi]
    have hh := ih (fun k hk => hp k (List.mem_cons_of_mem _ hk))
    change d ∣ start + i ∨ (windowCompositeMask rest start width).testBit i = true ↔ _
    rw [hh]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨d, List.mem_cons_self, h⟩
      · exact ⟨k, List.mem_cons_of_mem _ hk, h⟩
    · rintro ⟨k, hk, h⟩
      rcases List.mem_cons.mp hk with rfl | hm
      · exact Or.inl h
      · exact Or.inr ⟨k, hm, h⟩

end ErdosSelfridgeInterval
