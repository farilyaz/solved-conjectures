import CompactCertificateData

set_option autoImplicit false

namespace ErdosSelfridgeInterval.Tail

structure BasePage where
  start : Nat
  factors : List Nat
  candidates : List Nat
  deriving Lean.ToExpr

private def factorSieve (stop : Nat) : Array Nat := Id.run do
  let mut factors := Array.replicate stop 0
  for p in [2:(stop - 1).sqrt + 1] do
    if factors[p]! == 0 then
      for k in List.range' (p * p) ((stop - p * p + p - 1) / p) p do
        factors := factors.set! k p
  return factors

private def makePage (factors : Array Nat) (start stop : Nat) : BasePage :=
  let bases := List.range' start (stop - start)
  ⟨start, bases.map (fun p => factors[p]!),
    bases.filter (fun p => factors[p]! == 0)⟩

open Lean Elab Term in
/-- Build candidate pages with proper-divisor hints for bases starting at two. -/
elab "readBasePages " lo:num " to " stop:num " inPagesOf " pageSize:num : term => do
  let lower := lo.getNat
  let limit := stop.getNat
  let width := pageSize.getNat
  if lower < 2 || limit < lower || width == 0 then
    throwErrorAt stop "invalid base-catalogue range or page size"
  let factors := factorSieve limit
  let starts := List.range ((limit - lower + width - 1) / width)
  return toExpr (starts.map fun i =>
    let first := lower + i * width
    makePage factors first (min limit (first + width)))

open Lean Elab Term in
elab "readBaseList " stop:num : term => do
  let limit := stop.getNat
  return toExpr (makePage (factorSieve limit) 2 limit).candidates

def retainedBases : Nat → List Nat → List Nat
  | _, [] => []
  | p, d :: ds =>
    if Compact.isProperFactor p d then
      retainedBases (p + 1) ds
    else
      p :: retainedBases (p + 1) ds

def checkPages (stop : Nat) : Nat → List BasePage → Bool
  | start, [] => start == stop
  | start, page :: pages =>
      (start == page.start && page.candidates == retainedBases page.start page.factors) &&
        checkPages stop (start + page.factors.length) pages

def candidateBases (pages : List BasePage) : List Nat :=
  pages.flatMap BasePage.candidates

structure CheckedRow where
  lower : Nat
  upper : Nat
  witness : Nat
  divisors : List Nat
  deriving Lean.ToExpr

private def maxPower (p bound : Nat) : Nat → Nat → Nat
  | 0, result => result
  | fuel + 1, result =>
    if result * p ≤ bound then maxPower p bound fuel (result * p) else result

private def suggestedPowers (primes : List Nat) (k : Nat) : List Nat :=
  (primes.filter (· ≤ k)).map (fun p => maxPower p k (k.log2 + 1) 1)

private def reconstruct (primes : List Nat) (a b s h t : Nat) : Option CheckedRow := do
  guard (s ≤ b ∧ 2 ≤ h ∧ h ≤ b + 1 ∧ 1 ≤ t)
  let numerator := t * (suggestedPowers primes b).prod * (primes.filter (· ≤ s)).prod
  let omits := primes.filter fun p => h ≤ p && p ≤ b
  let divisor := omits.prod
  guard (numerator % divisor = 0)
  return ⟨a, b, numerator / divisor - 1, suggestedPowers primes a⟩

open Lean Elab Term in
/-- Propose witnesses and divisors from the specified rows of the original certificate. -/
elab "readTailRows " file:str " from " first:num " take " count:num : term => do
  let path : System.FilePath := ⟨← getFileName⟩
  let some directory := path.parent
    | throwErrorAt file "cannot locate the certificate directory"
  let lines := (← IO.FS.readFile (directory / file.getString)).trimAscii.toString.splitOn "\n"
  let batch := (lines.drop (first.getNat - 1)).take count.getNat
  if first.getNat == 0 || batch.length != count.getNat then
    throwErrorAt file "certificate slice falls outside the source file"
  let decoded ← batch.mapM fun line => do
    let kind :: fields := line.splitOn " "
      | throwErrorAt file "missing certificate row: {line}"
    let some values := fields.mapM String.toNat?
      | throwErrorAt file "invalid number in certificate row: {line}"
    return (kind, values)
  let limit := decoded.foldl (fun maxUpper (_, fields) => max maxUpper (fields[1]?.getD 0)) 0
  let primes := (makePage (factorSieve (limit + 1)) 2 (limit + 1)).candidates
  let rows ← decoded.mapM fun (kind, values) => do
    match kind, values with
    | "N", [a, b, n] => pure (⟨a, b, n, suggestedPowers primes a⟩ : CheckedRow)
    | "B", [a, b, s, h, t] =>
      let some row := reconstruct primes a b s h t
        | throwErrorAt file "cannot reconstruct row starting at {a}"
      pure row
    | _, _ => throwErrorAt file "invalid certificate row: {values}"
  return toExpr rows

def multiplyCoprime (acc d : Nat) : Nat :=
  if Nat.gcd (acc % d) d = 1 then acc * d else acc

def boundFromDivisors (ds : List Nat) : Nat :=
  ds.foldl multiplyCoprime 1

def checkPrimeDigits (row : CheckedRow) (p : Nat) : Bool :=
  let fuel := if row.upper < p * p then 2 else row.upper.log2 + 1
  Compact.checkDigits p fuel (max row.lower p) row.upper (row.witness % p ^ fuel)

def checkRow (bases : List Nat) (row : CheckedRow) : Bool :=
  (decide (row.upper + 1 < row.witness ∧ row.witness < boundFromDivisors row.divisors) &&
    row.divisors.all (fun d => decide (1 ≤ d ∧ d ≤ row.lower))) &&
    bases.all (fun p => decide (row.upper < p) || checkPrimeDigits row p)

def checkRows (bases : List Nat) (stop : Nat) : Nat → List CheckedRow → Bool
  | start, [] => start == stop
  | start, row :: rest =>
    (decide (row.lower = start ∧ start ≤ row.upper ∧ row.upper < stop) &&
      checkRow bases row) &&
      checkRows bases stop (row.upper + 1) rest

end ErdosSelfridgeInterval.Tail
