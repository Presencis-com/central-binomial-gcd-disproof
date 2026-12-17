module

public import Mathlib

@[expose] public section

/-!
# Challenge: Disproof of arXiv:2612.11603 (`gcdCoprimeBand_odd`)

Verbatim definitions and negation of `Arxiv.«2612.11603».gcdCoprimeBand_odd` from
`google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean`),
posed by Chan-Liang Chung in *On the greatest common divisor of central binomial coefficients
with coprime lower and upper indices* (arXiv:2612.11603).
-/

namespace Arxiv.«2612.11603»

/-- The largest prime power not exceeding `n`. -/
noncomputable def largestPrimePower (n : ℕ) : ℕ :=
  sSup {m | m ≤ n ∧ IsPrimePow m}

/-- The prime $p$ with $p^e$ the largest prime power not exceeding `n`. -/
noncomputable def distinguishedPrime (n : ℕ) : ℕ :=
  (largestPrimePower n).minFac

/-- Soulé's threshold $b(n) = n - p^e$, where $p^e$ is the largest prime power not exceeding
`n`. -/
noncomputable def soule (n : ℕ) : ℕ :=
  n - largestPrimePower n

/-- The gcd of the binomial coefficients $C(n, k)$ with $b(n) < k < n - b(n)$ and
$\gcd(n, k) = 1$. -/
noncomputable def gcdCoprimeBand (n : ℕ) : ℕ :=
  ((Finset.Ioo (soule n) (n - soule n)).filter (Nat.Coprime n)).gcd (n.choose ·)

/--
Disproof of Chan-Liang Chung's odd-integer conjecture (`gcdCoprimeBand_odd`):
it is NOT true that for every odd non-prime-power `n > 2`,
`gcdCoprimeBand n = n * distinguishedPrime n`.
Counterexample: `n = 3^21 + 3^6 + 3 = 10460353935`.
-/
theorem not_gcdCoprimeBand_odd :
    ¬ ∀ (n : ℕ), 2 < n → Odd n → ¬ IsPrimePow n →
      gcdCoprimeBand n = n * distinguishedPrime n := by
  sorry

end Arxiv.«2612.11603»
