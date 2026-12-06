import SievePrefixSums

set_option autoImplicit false

namespace ErdosSelfridgeInterval

namespace SievePrefix

def add (a b : SievePrefix) : SievePrefix :=
  ⟨a.lowBits + b.lowBits, a.highBits + b.highBits, a.squares + b.squares,
    a.inverse + b.inverse, a.count + b.count⟩

def zero : SievePrefix := ⟨0, 0, 0, 0, 0⟩

theorem add_assoc (a b c : SievePrefix) : (a.add b).add c = a.add (b.add c) := by
  cases a <;> cases b <;> cases c <;> simp [add, Nat.add_assoc]

theorem add_zero (a : SievePrefix) : a.add zero = a := by
  cases a <;> simp [add, zero]

theorem zero_add (a : SievePrefix) : zero.add a = a := by
  cases a <;> simp [add, zero]

end SievePrefix

private theorem sievePrefix_append (xs ys : List Nat) (cutoff : Nat) :
    sievePrefix (xs ++ ys) cutoff = (sievePrefix xs cutoff).add (sievePrefix ys cutoff) := by
  simp [sievePrefix, SievePrefix.add, weightedThrough, weightedSum,
    List.filter_append, List.map_append, List.sum_append]

private theorem sievePrefix_eq_zero {ps : List Nat} {cutoff : Nat}
    (h : ∀ p ∈ ps, cutoff < p) : sievePrefix ps cutoff = SievePrefix.zero := by
  have hf : (ps.filter fun p => decide (p ≤ cutoff)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have hn : ¬ p ≤ cutoff := by have := h p hp; omega
    simp [hn]
  simp [sievePrefix, SievePrefix.zero, weightedThrough, weightedSum, hf]

private theorem sievePrefix_eq_of_all_le {ps : List Nat} {x y : Nat}
    (hx : ∀ p ∈ ps, p ≤ x) (hxy : x ≤ y) : sievePrefix ps x = sievePrefix ps y := by
  have hf (bound : Nat) (hbound : x ≤ bound) :
      (ps.filter fun p => decide (p ≤ bound)) = ps := by
    apply List.filter_eq_self.mpr
    intro p hp
    exact decide_eq_true (Nat.le_trans (hx p hp) hbound)
  simp [sievePrefix, weightedThrough, weightedSum, hf x (Nat.le_refl _), hf y hxy]

/-- A cutoff, the number of primes consumed since the previous cutoff, and the prefix totals. -/
structure SievePrefixRow where
  cutoff : Nat
  length : Nat
  totals : SievePrefix
  deriving Lean.ToExpr

private def sameTotals (a b : SievePrefix) : Bool :=
  a.lowBits == b.lowBits && a.highBits == b.highBits && a.squares == b.squares &&
    a.inverse == b.inverse && a.count == b.count

private theorem sameTotals_eq {a b : SievePrefix} (h : sameTotals a b = true) : a = b := by
  cases a
  cases b
  simpa only [sameTotals, Bool.and_eq_true, beq_iff_eq, SievePrefix.mk.injEq, and_assoc] using h

/-- Check each prime in its cutoff interval and consume the input list exactly once. -/
def checkSievePrefixTrace : Nat → SievePrefix → List Nat → List SievePrefixRow → Bool
  | _, _, ps, [] => ps.isEmpty
  | prev, running, ps, row :: rows =>
    let next := ps.take row.length
    (decide (prev ≤ row.cutoff) &&
      next.all (fun p => decide (prev < p ∧ p ≤ row.cutoff)) &&
      sameTotals row.totals (running.add (sievePrefix next row.cutoff))) &&
      checkSievePrefixTrace row.cutoff row.totals (ps.drop row.length) rows

private theorem checkSievePrefixTrace_aux {prev : Nat} {running : SievePrefix}
    {ps : List Nat} {rows : List SievePrefixRow}
    (h : checkSievePrefixTrace prev running ps rows = true) :
    (∀ p ∈ ps, prev < p) ∧
      ∀ row ∈ rows, row.totals = running.add (sievePrefix ps row.cutoff) := by
  induction rows generalizing prev running ps with
  | nil =>
    have hnil : ps = [] := by simpa [checkSievePrefixTrace] using h
    simp [hnil]
  | cons row rows ih =>
    simp only [checkSievePrefixTrace, Bool.and_eq_true, decide_eq_true_eq] at h
    have hle := h.1.1.1
    have hnext p (hp : p ∈ ps.take row.length) : prev < p ∧ p ≤ row.cutoff :=
      of_decide_eq_true (List.all_eq_true.mp h.1.1.2 p hp)
    have htotal := sameTotals_eq h.1.2
    obtain ⟨hlater, hrows⟩ := ih h.2
    have hsplit := List.take_append_drop row.length ps
    constructor
    · intro p hp
      rw [← hsplit, List.mem_append] at hp
      rcases hp with hp | hp
      · exact (hnext p hp).1
      · exact Nat.lt_of_le_of_lt hle (hlater p hp)
    · intro r hr
      have happend := sievePrefix_append (ps.take row.length) (ps.drop row.length) r.cutoff
      rw [hsplit] at happend
      rcases List.mem_cons.mp hr with heq | hr
      · subst r
        rw [happend, sievePrefix_eq_zero hlater]
        cases hprefix : sievePrefix (ps.take row.length) row.cutoff
        simpa [hprefix, SievePrefix.add, SievePrefix.zero] using htotal
      · have hrc : row.cutoff ≤ r.cutoff := checkSievePrefixTrace_cutoffs h.2 r hr
        rw [hrows r hr, htotal, SievePrefix.add_assoc, happend,
          sievePrefix_eq_of_all_le (fun p hp => (hnext p hp).2) hrc]
where
  checkSievePrefixTrace_cutoffs {prev : Nat} {running : SievePrefix} {ps : List Nat}
      {rows : List SievePrefixRow} (h : checkSievePrefixTrace prev running ps rows = true)
      (r : SievePrefixRow) (hr : r ∈ rows) : prev ≤ r.cutoff := by
    induction rows generalizing prev running ps with
    | nil => simp at hr
    | cons row rows ih =>
      simp only [checkSievePrefixTrace, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hr with heq | hr
      · exact heq ▸ h.1.1.1
      · exact Nat.le_trans h.1.1.1 (ih h.2 hr)

theorem checkSievePrefixTrace_sound {ps : List Nat} {rows : List SievePrefixRow}
    (h : checkSievePrefixTrace 0 SievePrefix.zero ps rows = true) :
    ∀ row ∈ rows, row.totals = sievePrefix ps row.cutoff := by
  intro row hr
  rw [(checkSievePrefixTrace_aux h).2 row hr, SievePrefix.zero_add]

/-- Look up a proposed row and verify its cutoff before using its running totals. -/
def readSievePrefix (rows : Array SievePrefixRow) (cutoff index : Nat) : Option SievePrefix :=
  (rows[index]?).bind fun row =>
    if row.cutoff = cutoff then some row.totals else none

theorem readSievePrefix_sound {ps : List Nat} {rows : List SievePrefixRow}
    (h : checkSievePrefixTrace 0 SievePrefix.zero ps rows = true)
    {cutoff index : Nat} {totals : SievePrefix}
    (hread : readSievePrefix rows.toArray cutoff index = some totals) :
    totals = sievePrefix ps cutoff := by
  unfold readSievePrefix at hread
  cases hrow : rows.toArray[index]? with
  | none => simp [hrow] at hread
  | some row =>
    simp only [hrow, Option.bind_some] at hread
    split at hread
    next heq =>
      have hmem : row ∈ rows := by
        have ha := Array.mem_of_getElem? hrow
        simpa using ha
      have hs := checkSievePrefixTrace_sound h row hmem
      simpa only [Option.some.inj hread, heq] using hs
    next => contradiction

/-- Indices into a shared table at the four cutoffs used by one block. -/
structure SieveBlockPrefixIndices where
  cutoff : Nat
  omittedAbove : Nat
  lower : Nat
  upper : Nat
  deriving Lean.ToExpr

def readSieveBlockTotals (rows : Array SievePrefixRow)
    (block : SieveBlock) (indices : SieveBlockPrefixIndices) : Option SieveTotals := do
  let y ← readSievePrefix rows block.cutoff indices.cutoff
  let z ← readSievePrefix rows block.omittedAbove indices.omittedAbove
  let a ← readSievePrefix rows block.lower indices.lower
  let b ← readSievePrefix rows block.upper indices.upper
  return totalsFromPrefixes y z a b

theorem readSieveBlockTotals_sound {ps : List Nat} {rows : List SievePrefixRow}
    (h : checkSievePrefixTrace 0 SievePrefix.zero ps rows = true)
    {block : SieveBlock} {indices : SieveBlockPrefixIndices} {totals : SieveTotals}
    (hgeo : block.Geometry)
    (hread : readSieveBlockTotals rows.toArray block indices = some totals) :
    totals = block.totalsFrom ps := by
  unfold readSieveBlockTotals at hread
  cases hy : readSievePrefix rows.toArray block.cutoff indices.cutoff with
  | none => simp [hy] at hread
  | some y =>
    cases hz : readSievePrefix rows.toArray block.omittedAbove indices.omittedAbove with
    | none => simp [hy, hz] at hread
    | some z =>
      cases ha : readSievePrefix rows.toArray block.lower indices.lower with
      | none => simp [hy, hz, ha] at hread
      | some a =>
        cases hb : readSievePrefix rows.toArray block.upper indices.upper with
        | none => simp [hy, hz, ha, hb] at hread
        | some b =>
          rw [hy, hz, ha, hb] at hread
          have hexact := Option.some.inj (show some (totalsFromPrefixes y z a b) = some totals from hread)
          rw [← hexact, readSievePrefix_sound h hy, readSievePrefix_sound h hz,
            readSievePrefix_sound h ha, readSievePrefix_sound h hb]
          exact totalsFromPrefixes_eq block ps hgeo

/-- A trace batch proves every row and its final running total relative to its input total. -/
structure ExactSievePrefixBatch (lo hi : Nat) (initial final : SievePrefix)
    (primes : List Nat) (rows : List SievePrefixRow) : Prop where
  primeBounds : ∀ p ∈ primes, lo < p ∧ p ≤ hi
  rowBounds : ∀ r ∈ rows, lo < r.cutoff ∧ r.cutoff ≤ hi
  rowExact : ∀ r ∈ rows, r.totals = initial.add (sievePrefix primes r.cutoff)
  finalExact : final = initial.add (sievePrefix primes hi)

def lastSievePrefix (rows : List SievePrefixRow) : SievePrefix :=
  (rows.getLast?.map SievePrefixRow.totals).getD SievePrefix.zero

def checkSievePrefixBatch (lo hi : Nat) (initial : SievePrefix)
    (primes : List Nat) (rows : List SievePrefixRow) : Bool :=
  checkSievePrefixTrace lo initial primes rows &&
    primes.all (fun p => decide (p ≤ hi)) &&
    rows.all (fun row => decide (lo < row.cutoff ∧ row.cutoff ≤ hi)) &&
    rows.getLast?.any (fun row => row.cutoff == hi)

theorem checkSievePrefixBatch_sound {lo hi : Nat} {initial : SievePrefix}
    {primes : List Nat} {rows : List SievePrefixRow}
    (h : checkSievePrefixBatch lo hi initial primes rows = true) :
    ExactSievePrefixBatch lo hi initial (lastSievePrefix rows) primes rows := by
  simp only [checkSievePrefixBatch, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlo, hexact⟩ := checkSievePrefixTrace_aux h.1.1.1
  refine ⟨fun p hp => ⟨hlo p hp, h.1.1.2 p hp⟩, h.1.2, hexact, ?_⟩
  cases hlast : rows.getLast? with
  | none => simp [hlast] at h
  | some row =>
    have hstop : row.cutoff = hi := by simpa [hlast] using h.2
    simpa [lastSievePrefix, hlast, hstop] using hexact row (List.mem_of_getLast? hlast)

theorem ExactSievePrefixBatch.append {lo mid hi : Nat}
    {initial middle final : SievePrefix} {as bs : List Nat} {left right : List SievePrefixRow}
    (a : ExactSievePrefixBatch lo mid initial middle as left)
    (b : ExactSievePrefixBatch mid hi middle final bs right)
    (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    ExactSievePrefixBatch lo hi initial final (as ++ bs) (left ++ right) := by
  have hrightZero {cutoff : Nat} (hc : cutoff ≤ mid) :
      sievePrefix bs cutoff = SievePrefix.zero :=
    sievePrefix_eq_zero fun p hp => Nat.lt_of_le_of_lt hc (b.primeBounds p hp).1
  have hleftFixed {cutoff : Nat} (hc : mid ≤ cutoff) :
      sievePrefix as mid = sievePrefix as cutoff :=
    sievePrefix_eq_of_all_le (fun p hp => (a.primeBounds p hp).2) hc
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with ha | hb
    · exact ⟨(a.primeBounds p ha).1, Nat.le_trans (a.primeBounds p ha).2 hhi⟩
    · exact ⟨Nat.lt_of_le_of_lt hlo (b.primeBounds p hb).1, (b.primeBounds p hb).2⟩
  · intro row hrow
    rcases List.mem_append.mp hrow with ha | hb
    · exact ⟨(a.rowBounds row ha).1, Nat.le_trans (a.rowBounds row ha).2 hhi⟩
    · exact ⟨Nat.lt_of_le_of_lt hlo (b.rowBounds row hb).1, (b.rowBounds row hb).2⟩
  · intro row hrow
    rw [sievePrefix_append]
    rcases List.mem_append.mp hrow with ha | hb
    · rw [a.rowExact row ha, hrightZero (a.rowBounds row ha).2, SievePrefix.add_zero]
    · rw [b.rowExact row hb, a.finalExact, SievePrefix.add_assoc,
        hleftFixed (Nat.le_of_lt (b.rowBounds row hb).1)]
  · rw [b.finalExact, a.finalExact, SievePrefix.add_assoc, sievePrefix_append, hleftFixed hhi]


end ErdosSelfridgeInterval
