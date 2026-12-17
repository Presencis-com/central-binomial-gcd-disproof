# Disproof of arXiv:2612.11603 (`gcdCoprimeBand_odd`)

A self-contained, kernel-checked Lean 4 refutation of the odd-integer conjecture
(`Arxiv.«2612.11603».gcdCoprimeBand_odd`) from Chan-Liang Chung,
*On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*
([arXiv:2612.11603](https://arxiv.org/abs/2612.11603)), tracked in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean).

## The Counterexample

The conjecture asserts that for every odd integer $n > 2$ that is not a prime power,

$$\gcd\left\{\binom{n}{k} : b(n) < k < n - b(n),\ \gcd(n, k) = 1\right\} = n \cdot p,$$

where $p^e$ is the largest prime power $\le n$ and $b(n) = n - p^e$ is Soulé's threshold.

Take

$$n = 3^{21} + 3^6 + 3 = 10{,}460{,}353{,}935 = 3 \cdot 5 \cdot 43 \cdot 16{,}217{,}603.$$

1. **Hypotheses:** $n > 2$ is odd and composite with distinct prime factors $3$ and $5$, so it is not a prime power.
2. **Largest prime power & Soulé threshold:** $p = 10{,}460{,}353{,}873$ is prime (certified by a 5-step Pocklington chain $593 \to 104{,}369 \to 208{,}739 \to 417{,}479 \to 217{,}924{,}039 \to 10{,}460{,}353{,}873$, all with base $a = 2$), and every integer in $(p, n]$ has two distinct prime factors. Hence `largestPrimePower n = p`, `distinguishedPrime n = p ≠ 3`, and `soule n = 62`.
3. **Target 3-adic valuation:** $v_3(n) = 1$ and $3 \nmid p$, so $n \cdot p \equiv 3 \pmod 9$ and in particular $9 \nmid n \cdot p$.
4. **Actual 3-adic valuation on the coprime central band:** By Legendre's formula evaluated at $3^1$, $3^6$, and $3^{21}$, every $k \in (0, n)$ with $3 \nmid k$ satisfies $v_3\binom{n}{k} \ge 2$ unless $k \in \{1, 2, 730, 731, n - 731, n - 730, n - 2, n - 1\}$.
   - $k \in \{1, 2, n - 2, n - 1\}$ lie outside the central band $(62, n - 62)$.
   - $730$ and $n - 730$ are divisible by $5 \mid n$, so they are not coprime to $n$.
   - $731$ and $n - 731$ are divisible by $43 \mid n$, so they are not coprime to $n$.

Therefore $9 \mid \binom{n}{k}$ for every $k \in (62, n - 62)$ with $\gcd(n, k) = 1$, whence $9 \mid \mathrm{gcdCoprimeBand}(n) \ne n \cdot p$.

## Verification

- Toolchain: `leanprover/lean4:v4.36.0` + `Mathlib v4.36.0`
- Axioms: `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero `native_decide`)
- Palomar challenge/solution pair: `ChallengeCentralBinomialGcd` / `SolutionCentralBinomialGcd` (`comparator.json`)

## Attribution & Disclosure

Counterexample discovery and Lean 4 formalization were conducted using AI-assisted proof search and formalization directed, reviewed, and verified by Scott Brown (Presencis Ltd).
