import SieveMarginArithmetic

set_option autoImplicit false

namespace ErdosSelfridgeInterval

def weightedSum (keep : Nat → Bool) (weight : Nat → Nat) (bases : List Nat) : Nat :=
  ((bases.filter keep).map weight).sum

private theorem weightedSum_or {left right : Nat → Bool} (weight : Nat → Nat)
    (bases : List Nat) (separate : ∀ p : Nat, left p = true → right p = false) :
    weightedSum (fun p => left p || right p) weight bases =
      weightedSum left weight bases + weightedSum right weight bases := by
  induction bases with
  | nil => rfl
  | cons p rest ih =>
    have ih' := ih
    unfold weightedSum at ih' ⊢
    cases heq : left p with
    | false =>
      cases hr : right p with
      | false => simp [heq, hr, ih']
      | true => simp [heq, hr, ih', Nat.add_left_comm]
    | true =>
      have hr := separate p heq
      simp [heq, hr, ih', Nat.add_assoc]

def weightedThrough (weight : Nat → Nat) (bases : List Nat) (cutoff : Nat) : Nat :=
  weightedSum (fun p => decide (p ≤ cutoff)) weight bases

private def weightedBetween (weight : Nat → Nat) (bases : List Nat) (lo hi : Nat) : Nat :=
  weightedSum (fun p => decide (lo < p ∧ p ≤ hi)) weight bases

private theorem weightedThrough_split (weight : Nat → Nat) (bases : List Nat)
    {lo hi : Nat} (h : lo ≤ hi) :
    weightedThrough weight bases hi =
      weightedThrough weight bases lo + weightedBetween weight bases lo hi := by
  have heq : (fun p : Nat => decide (p ≤ hi)) =
      (fun p : Nat => decide (p ≤ lo) || decide (lo < p ∧ p ≤ hi)) := by
    funext p
    by_cases hl : p ≤ lo
    · have hh : p ≤ hi := Nat.le_trans hl h
      simp [hl, hh]
    · have hlt : lo < p := by omega
      simp [hl, hlt]
  unfold weightedThrough weightedBetween
  rw [heq]
  apply weightedSum_or
  intro p hp
  have hl : p ≤ lo := of_decide_eq_true hp
  have hn : ¬ lo < p := by omega
  simp [hn]

private theorem weightedThrough_sub (weight : Nat → Nat) (bases : List Nat)
    {lo hi : Nat} (h : lo ≤ hi) :
    weightedThrough weight bases hi - weightedThrough weight bases lo =
      weightedBetween weight bases lo hi := by
  rw [weightedThrough_split weight bases h, Nat.add_sub_cancel_left]

/-- The five running totals at a given prime cutoff. -/
structure SievePrefix where
  lowBits : Nat
  highBits : Nat
  squares : Nat
  inverse : Nat
  count : Nat
  deriving Lean.ToExpr, DecidableEq

def sievePrefix (bases : List Nat) (cutoff : Nat) : SievePrefix where
  lowBits := weightedThrough Nat.log2 bases cutoff
  highBits := weightedThrough (fun p => bitWidth (p - 1)) bases cutoff
  squares := weightedThrough (fun p => ceilingDiv sieveScale (p * p)) bases cutoff
  inverse := weightedThrough (fun p => ceilingDiv sieveScale p) bases cutoff
  count := weightedThrough (fun _ => 1) bases cutoff

/-- Reconstruct the inputs to the block margin from its four prime prefixes. -/
def totalsFromPrefixes (y z a b : SievePrefix) : SieveTotals :=
  ⟨a.lowBits - z.lowBits, y.highBits,
    (z.squares - y.squares) + (b.squares - a.squares),
    a.inverse - z.inverse, a.count - z.count⟩

private theorem sum_one_eq_length (bases : List Nat) :
    (bases.map fun _ => (1 : Nat)).sum = bases.length := by
  induction bases with
  | nil => rfl
  | cons p rest ih => simp [ih, Nat.add_comm]

/-- Exact prime prefixes reconstruct the five totals used by the original bridge. -/
theorem totalsFromPrefixes_eq (block : SieveBlock) (bases : List Nat) (geometry : block.Geometry) :
    totalsFromPrefixes (sievePrefix bases block.cutoff)
      (sievePrefix bases block.omittedAbove) (sievePrefix bases block.lower)
      (sievePrefix bases block.upper) = block.totalsFrom bases := by
  have hy : block.cutoff ≤ block.omittedAbove := Nat.le_of_lt geometry.2.1
  have hz : block.omittedAbove ≤ block.lower := Nat.le_of_lt geometry.2.2.1
  have hab : block.lower ≤ block.upper := geometry.2.2.2.1
  unfold totalsFromPrefixes sievePrefix SieveBlock.totalsFrom
  dsimp only
  rw [weightedThrough_sub _ _ hz, weightedThrough_sub _ _ hy, weightedThrough_sub _ _ hab,
    weightedThrough_sub _ _ hz, weightedThrough_sub _ _ hz]
  congr 1
  · have heq : (fun p : Nat => decide (block.cutoff < p ∧ p ≤ block.omittedAbove) ||
          decide (block.lower < p ∧ p ≤ block.upper)) =
        (fun p : Nat => decide ((block.cutoff < p ∧ p ≤ block.omittedAbove) ∨
          (block.lower < p ∧ p ≤ block.upper))) := by
      funext p
      simp
    have hu := weightedSum_or (fun p => ceilingDiv sieveScale (p * p)) bases
      (left := fun p => decide (block.cutoff < p ∧ p ≤ block.omittedAbove))
      (right := fun p => decide (block.lower < p ∧ p ≤ block.upper)) (by
        intro p hp
        have hs : block.cutoff < p ∧ p ≤ block.omittedAbove := of_decide_eq_true hp
        have hn : ¬ block.lower < p := by omega
        simp [hn])
    rw [heq] at hu
    exact hu.symm
  · exact sum_one_eq_length _

end ErdosSelfridgeInterval
