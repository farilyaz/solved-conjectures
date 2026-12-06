# The exact exceptions to the Erdős–Selfridge least-common-multiple bound

The only exceptions are **2, 3 and 6**. For every integer $`k\ge7`$, there is an integer $`n`$ strictly between $`k+1`$ and the least common multiple of $`1,\ldots,k`$ such that every prime divisor of $`\binom nk`$ exceeds $`k`$. The inequality also holds at 4 and 5. [Complete proof](PROOF.md)

Ecklund, Erdős and Selfridge introduced the least such integer $`g(k)`$ in 1974. On page 649 they suggested that $`g(k)<\mathrm{lcm}(1,\ldots,k)`$ throughout the range. Their table on page 647 already shows the small exceptions. In September 2026, Ethan Yang proved the inequality for every sufficiently large index and formalized that theorem in Lean. The result here makes the cutoff explicit and determines the entire exceptional set. The growth rate of $`g(k)`$ and the successive-ratio conjectures in Erdős problem 1095 remain open. [1974 paper](https://users.renyi.hu/~p_erdos/1974-01.pdf) · [Yang’s proof](https://github.com/ethn-y/erdos-1095-lean) · [Problem 1095](https://www.erdosproblems.com/1095)

A finite sieve based on Yang’s construction works for every $`k\ge4{,}000{,}000`$. Below that point, 740 interval certificates prove the required sieve estimates and 448 explicit witnesses cover the smallest range. The proof has received independent AI-agent review. The full classification has a written, computer-assisted proof. [Review and source audit](REVIEW.md) · [Integer sieve verifier](bridge.py) · [Witness verifier](witnesses.py) · [Witness data](cert.txt)

If you use this classification, please cite Cinna Davis’s project and the result record. Credit Ecklund, Erdős and Selfridge for the question and Ethan Yang for the eventual theorem and sieve construction. [Project](https://itsdavis.com/) · [Result source](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-1095-uniform-lcm)

## Lean interval-certificate checkpoint

[IntervalDigits.lean](IntervalDigits.lean) proves the general digit bound used by `witnesses.py`. The [Lucas bridge](IntervalWitnesses.lean) turns the digit inequalities into the binomial witness condition. [CertificateRows.lean](CertificateRows.lean) reconstructs and checks the first 64 certificate rows, covering indices 7 through 527. [SmallIndices.lean](SmallIndices.lean) proves that the least admissible values for indices 2 through 6 are 6, 7, 7, 23 and 62, respectively.

[CompactCertificateData.lean](CompactCertificateData.lean) expands the witness formulas and supplies candidate divisors during elaboration. Its kernel checks verify each divisor before skipping a base and use smaller residues to check the witness digits. [CompactCertificateSoundness.lean](CompactCertificateSoundness.lean) proves that these checks imply the original binomial witness condition for every covered index.

The [combined classification](FiniteClassificationThrough100000.lean) checks all 448 certificate rows and gives exactly the exceptions 2, 3 and 6 through index 100,000. For the final 248 rows, [TailBaseCatalogue.lean](TailBaseCatalogue.lean) certifies that the shared list retains every prime in the witness range. [TailCertificateSoundness.lean](TailCertificateSoundness.lean) checks the LCM lower bound by multiplying only coprime factors that divide the source LCM. The [hosted run](https://github.com/farilyaz/solved-conjectures/actions/runs/47554404022) strictly compiled and replayed the 16 final batch modules and the shared catalogue.

### Finite-sieve arithmetic

[SieveBlockGeometry.lean](SieveBlockGeometry.lean) reconstructs all 740 blocks from the schedule in `bridge.py`. It proves their coverage of 100,000 through 4,000,000, the range and separation inequalities, and the scaled discrepancy bound from the integer margin.

[SieveMargins.lean](SieveMargins.lean) reads the five proposed totals per block from `bridge.py --emit-block-totals`. Lean checks the arithmetic of every proposed margin and proves that the minimum is 463 bits. [SieveMarginArithmetic.lean](SieveMarginArithmetic.lean) derives the funding and discrepancy bounds under the explicit assumption that the proposed totals equal the sums over the supplied bases. [SieveDensityCap.lean](SieveDensityCap.lean) proves the rounding bound for the scaled rational density under the same exact-totals hypothesis.

[SieveResidueCounts.lean](SieveResidueCounts.lean) proves the exact count of one residue class among the first positive multipliers and the corresponding discrepancy bound of one.

[SievePrimeMask.lean](SievePrimeMask.lean) specifies the composite mask using divisibility by trial primes. [SievePrimeWindowsSoundness.lean](SievePrimeWindowsSoundness.lean) proves that checked windows contain exactly their primes, and certifies all five prime-dependent totals and the funding and density bounds for the first block, from 100,000 through 100,500. [FiniteSievePrimeList.lean](FiniteSievePrimeList.lean) combines the contiguous windows into a duplicate-free list of all primes up to 4,000,000. All 16 numerical window modules passed compilation and kernel replay in the [hosted verification run](https://github.com/farilyaz/solved-conjectures/actions/runs/47647742285).

[SievePrefixSums.lean](SievePrefixSums.lean) expresses the five block totals as differences of four prime prefixes. [SievePrefixTrace.lean](SievePrefixTrace.lean) proves that a trace which assigns each prime to its cutoff interval yields exact prefix values. The `bridge.py --emit-prefix-trace` command emits the 2,960 proposed rows for all block cutoffs. The remaining tasks are to check those rows in Lean and recover the exact totals for all 740 blocks, bound the combined residue-class discrepancy, and complete the witness-existence argument.

Run from the repository root with the pinned toolchain.

```sh
cd lean
lake exe cache get Mathlib.Data.Nat.Choose.Lucas Mathlib.Data.Nat.Prime.Factorial \
  Mathlib.Algebra.GCDMonoid.Finset Mathlib.Order.Interval.Finset.Nat Mathlib.Data.Rat.Cast.Order \
  Mathlib.Data.Nat.Prime.Defs Mathlib.Data.List.Nodup
lake env sh <<'SH'
set -eu
src=../research/erdos-1095-uniform-lcm
build=$(mktemp -d)
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
modules="IntervalDigits IntervalWitnesses CertificateRows SmallIndices
CompactCertificateData CompactRows CompactRowsMore CompactCertificateSoundness FiniteClassification
CompactRows101To128 CompactRows129To160 CompactRows161To200
FiniteClassificationThrough10247 SieveBlockGeometry SieveMargins SieveMarginArithmetic
SieveDensityCap SieveResidueCounts SievePrimeMask SievePrimeWindowsData
SievePrimeWindowsSoundness SievePrefixSums SievePrefixTrace TailCertificateData TailBaseList TailBaseCatalogue TailCertificateSoundness"
for module in $modules; do
  lean -DwarningAsError=true -j1 -s 131072 -R "$src" -o "$build/$module.olean" "$src/$module.lean"
done
for file in "$src"/TailRows*.lean "$src"/SieveWindows[0-9][0-9].lean; do
  module=$(basename "$file" .lean)
  lean -DwarningAsError=true -j1 -s 131072 -R "$src" -o "$build/$module.olean" "$file"
  leanchecker -v "$module"
done
for module in FiniteClassificationThrough100000 FiniteSievePrimeList; do
  lean -DwarningAsError=true -j1 -s 131072 -R "$src" -o "$build/$module.olean" "$src/$module.lean"
done
for module in $modules FiniteClassificationThrough100000 FiniteSievePrimeList; do
  leanchecker -v "$module"
done
SH
```
