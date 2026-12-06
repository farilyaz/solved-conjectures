import SievePrimeMask
import SieveMarginArithmetic
import Init.Data.Nat.Sqrt.Basic
import Lean.Elab.Term

set_option autoImplicit false

namespace ErdosSelfridgeInterval

private def trialDivisorProposal : List Nat :=
  (List.range' 2 1999).filter fun p =>
    (List.range' 2 (p.sqrt - 1)).all fun d => p % d != 0

open Lean Elab Term in
local elab "readTrialDivisors" : term => do
  return toExpr trialDivisorProposal

/-- The proposed list of trial divisors from 2 through 2000. -/
noncomputable def sieveTrialDivisors : List Nat := readTrialDivisors

/-- The small divisor list is the result of trial division through the square root. -/
theorem sieveTrialDivisors_eq :
    sieveTrialDivisors = (List.range' 2 1999).filter (fun p =>
      (List.range' 2 (p.sqrt - 1)).all fun d => p % d != 0) := by
  decide +kernel

/-- Unmarked natural numbers in the half-open window. -/
def windowPrimeValues (mask start width : Nat) : List Nat :=
  ((List.range width).filter fun i => !mask.testBit i).map (start + ·)

structure SievePrimeWindow where
  start : Nat
  width : Nat
  mask : Nat
  candidates : List Nat
  deriving Lean.ToExpr

open Lean Elab Term in
/-- Propose word masks and candidate lists. Their equalities are checked by the kernel. -/
elab "readPrimeWindows " lo:num " to " hi:num " inPagesOf " page:num : term => do
  let lower := lo.getNat
  let stop := hi.getNat
  let size := page.getNat
  if lower > stop || size == 0 then
    throwErrorAt page "invalid sieve window size"
  let windows := (List.range ((stop - lower + size - 1) / size)).map fun page =>
    let start := lower + page * size
    let width := min size (stop - start)
    let mask := windowCompositeMask trialDivisorProposal start width
    (⟨start, width, mask, windowPrimeValues mask start width⟩ : SievePrimeWindow)
  return toExpr windows

noncomputable def checkPrimeWindows (stop : Nat) : Nat → List SievePrimeWindow → Bool
  | start, [] => start == stop
  | start, row :: rest =>
    (decide (row.start = start ∧ start + row.width ≤ stop) &&
      row.mask == windowCompositeMask sieveTrialDivisors start row.width &&
      row.candidates == windowPrimeValues row.mask start row.width) &&
      checkPrimeWindows stop (start + row.width) rest

def primeWindowValues (windows : List SievePrimeWindow) : List Nat :=
  windows.flatMap SievePrimeWindow.candidates

set_option maxRecDepth 131072 in
noncomputable def firstSieveWindows : List SievePrimeWindow :=
  readPrimeWindows 2001 to 100501 inPagesOf 8192

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem firstSieveWindows_checked : checkPrimeWindows 100501 2001 firstSieveWindows = true := by
  decide +kernel

noncomputable def firstBlockPrimeList : List Nat :=
  sieveTrialDivisors ++ primeWindowValues firstSieveWindows

/-- The first block of the published finite-sieve schedule. -/
def firstSieveBlock : SieveBlock :=
  ⟨100000, 100500, 100000 / 72, 100000 - 100000 / 16⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem firstBlock_exactTotals :
    proposedSieveTotals.head? = some (firstSieveBlock.totalsFrom firstBlockPrimeList) := by
  decide +kernel

end ErdosSelfridgeInterval
