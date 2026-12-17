module

public import Mathlib

@[expose] public section

/-!
# Disproof of arXiv:2612.11603 (`gcdCoprimeBand_odd`)

Refutes Chan-Liang Chung's odd-integer conjecture (`gcdCoprimeBand_odd` in
`FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean`), which asserts that for every
odd non-prime-power integer $n > 2$, $\gcd B_1(n) = n \cdot p$, where $p^e$ is the largest prime
power not exceeding $n$ and $B_1(n) = \{\binom{n}{k} : n - p^e < k < p^e,\ \gcd(n, k) = 1\}$.

## Counterexample

Take $n = 3^{21} + 3^6 + 3 = 10460353935 = 3 \cdot 5 \cdot 43 \cdot 16217603$.
- $n > 2$ is odd and not a prime power ($3 \mid n$ and $5 \mid n$).
- The largest prime power $\le n$ is the prime $p = 10460353873$ (certified via a 5-step
  Pocklington primality chain down to $593$, with explicit coprime factor pairs certifying that
  none of the $62$ integers in $(p, n]$ is a prime power).
- Thus `distinguishedPrime n = p = 10460353873` and `soule n = 62`.
- Since $v_3(n) = 1$ and $p \ne 3$, we have $9 \nmid n \cdot p$ (indeed $n \cdot p \equiv 3 \pmod 9$).
- By Legendre's formula at $3^1, 3^6, 3^{21}$, the only integers $k \in (0, n)$ with $3 \nmid k$
  and $v_3(\binom{n}{k}) = 1$ are
  $k \in \{1, 2, 730, 731, n - 731, n - 730, n - 2, n - 1\}$.
  Here $\{1, 2, n - 2, n - 1\}$ lie outside the central band $(62, n - 62)$,
  while $5 \mid \gcd(730, n)$, $43 \mid \gcd(731, n)$, $43 \mid \gcd(n - 731, n)$, and
  $5 \mid \gcd(n - 730, n)$.
- Therefore $9 \mid \binom{n}{k}$ for every $k \in (62, n - 62)$ with $\gcd(n, k) = 1$,
  so $9 \mid \mathrm{gcdCoprimeBand}(n)$, contradicting $\mathrm{gcdCoprimeBand}(n) = n \cdot p$.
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

section DisproofAux

/-- Counterexample integer `N₀ = 3^21 + 3^6 + 3 = 10460353935`. -/
private abbrev N₀ : ℕ := 10460353935

/-- Largest prime power `≤ N₀`: the prime `P₀ = 10460353873 = N₀ - 62`. -/
private abbrev P₀ : ℕ := 10460353873

/-- Structurally recursive binary modular exponentiation for kernel-checked Pocklington witnesses. -/
private def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := modPowFuel fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

private lemma modPowFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    modPowFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [modPowFuel]
  | succ fuel ih =>
    unfold modPowFuel
    by_cases he0 : e = 0
    · simp [he0]
    · simp only [he0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [ih (e / 2) hlt]
      by_cases hpar : e % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have he2 : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he2, pow_add]
        rw [← Nat.mul_mod]
      · simp only [hpar, ↓reduceIte]
        have he2 : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he2, pow_add, pow_add, pow_one]
        rw [← Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m,
            ← Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a m]

/-- Pocklington primality criterion with a single prime divisor `q ∣ p - 1` exceeding `√p`. -/
private lemma prime_of_pocklington {p q a fuel : ℕ} (hp : 2 ≤ p) (hq : q.Prime)
    (hdvd : q ∣ p - 1) (hsq : p < q ^ 2) (hfuel : p - 1 < 2 ^ fuel)
    (hferm : modPowFuel fuel a (p - 1) p = 1)
    (hpos : 1 ≤ modPowFuel fuel a ((p - 1) / q) p)
    (hcop : Nat.Coprime (modPowFuel fuel a ((p - 1) / q) p - 1) p) : p.Prime := by
  have hfuel_sub : (p - 1) / q < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
  rw [modPowFuel_eq fuel a (p - 1) p hfuel] at hferm
  rw [modPowFuel_eq fuel a ((p - 1) / q) p hfuel_sub] at hpos hcop
  by_contra hnp
  set r := p.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact r.Prime := ⟨hr_prime⟩
  set x : ZMod r := (a : ZMod r)
  have hcast_mod : ∀ k : ℕ, ((a ^ k % p : ℕ) : ZMod r) = x ^ k := by
    intro k
    have hdm : p * (a ^ k / p) + a ^ k % p = a ^ k := Nat.div_add_mod (a ^ k) p
    have hr0 : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).mpr hr_dvd
    have hc := congrArg (Nat.cast : ℕ → ZMod r) hdm
    push_cast at hc
    rw [hr0, zero_mul, zero_add] at hc
    exact hc
  have hx_pow : x ^ (p - 1) = 1 := by
    have h1 := hcast_mod (p - 1)
    rw [hferm] at h1
    simpa using h1.symm
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hp1 : p - 1 ≠ 0 := by omega
    rw [hx0, zero_pow hp1] at hx_pow
    exact zero_ne_one hx_pow
  have hx_sub : x ^ ((p - 1) / q) ≠ 1 := by
    intro heq
    set rem := a ^ ((p - 1) / q) % p
    have hrem : (rem : ZMod r) = 1 := by
      have h1 := hcast_mod ((p - 1) / q)
      exact h1.trans heq
    have hsub0 : ((rem - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub hpos, hrem, Nat.cast_one, sub_self]
    have hrdvd1 : r ∣ rem - 1 := (ZMod.natCast_eq_zero_iff (rem - 1) r).mp hsub0
    have hrgcd : r ∣ Nat.gcd (rem - 1) p := Nat.dvd_gcd hrdvd1 hr_dvd
    rw [hcop.gcd_eq_one] at hrgcd
    exact hr_prime.not_dvd_one hrgcd
  have hd_dvd_pm1 : orderOf x ∣ p - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have hd_ndvd : ¬ (orderOf x ∣ (p - 1) / q) := by
    intro hd
    rcases hd with ⟨c, hc⟩
    apply hx_sub
    rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
  have hq_dvd_d : q ∣ orderOf x := by
    by_contra hnq
    have hcop_dq : Nat.Coprime (orderOf x) q := (hq.coprime_iff_not_dvd.mpr hnq).symm
    have hpm1 : p - 1 = q * ((p - 1) / q) := (Nat.mul_div_cancel' hdvd).symm
    rw [hpm1] at hd_dvd_pm1
    exact hd_ndvd (hcop_dq.dvd_of_dvd_mul_left hd_dvd_pm1)
  have hx_flt : x ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne
  have hd_dvd_rm1 : orderOf x ∣ r - 1 := orderOf_dvd_of_pow_eq_one hx_flt
  have hq_dvd_rm1 : q ∣ r - 1 := dvd_trans hq_dvd_d hd_dvd_rm1
  have hr_two : 2 ≤ r := hr_prime.two_le
  have hq_le_rm1 : q ≤ r - 1 := Nat.le_of_dvd (by omega) hq_dvd_rm1
  have hq_lt_r : q < r := by omega
  have hq2_le_r2 : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hq_lt_r.le 2
  exact absurd (le_trans hq2_le_r2 hr_sq) (not_le.mpr hsq)

private lemma prime_593 : Nat.Prime 593 := by norm_num

private lemma prime_104369 : Nat.Prime 104369 :=
  prime_of_pocklington (q := 593) (a := 2) (fuel := 20) (by decide) prime_593
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma prime_208739 : Nat.Prime 208739 :=
  prime_of_pocklington (q := 104369) (a := 2) (fuel := 20) (by decide) prime_104369
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma prime_417479 : Nat.Prime 417479 :=
  prime_of_pocklington (q := 208739) (a := 2) (fuel := 20) (by decide) prime_208739
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma prime_217924039 : Nat.Prime 217924039 :=
  prime_of_pocklington (q := 417479) (a := 2) (fuel := 30) (by decide) prime_417479
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma prime_P0 : Nat.Prime P₀ :=
  prime_of_pocklington (q := 217924039) (a := 2) (fuel := 36) (by decide) prime_217924039
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- An integer divisible by two coprime integers greater than `1` is not a prime power. -/
private lemma not_isPrimePow_of_coprime_dvd {x d₁ d₂ : ℕ}
    (h1 : 1 < d₁) (h2 : 1 < d₂) (hd1 : d₁ ∣ x) (hd2 : d₂ ∣ x)
    (hcop : Nat.Coprime d₁ d₂) : ¬ IsPrimePow x := by
  intro hpp
  rw [isPrimePow_nat_iff] at hpp
  rcases hpp with ⟨p, k, hp, _, rfl⟩
  have hq1_prime : d₁.minFac.Prime := Nat.minFac_prime (by omega)
  have hq1_dvd_pk : d₁.minFac ∣ p ^ k := dvd_trans (Nat.minFac_dvd d₁) hd1
  have hq1_eq : d₁.minFac = p := (Nat.prime_dvd_prime_iff_eq hq1_prime hp).mp
    (hq1_prime.dvd_of_dvd_pow hq1_dvd_pk)
  have hp_dvd_d1 : p ∣ d₁ := hq1_eq ▸ Nat.minFac_dvd d₁
  have hq2_prime : d₂.minFac.Prime := Nat.minFac_prime (by omega)
  have hq2_dvd_pk : d₂.minFac ∣ p ^ k := dvd_trans (Nat.minFac_dvd d₂) hd2
  have hq2_eq : d₂.minFac = p := (Nat.prime_dvd_prime_iff_eq hq2_prime hp).mp
    (hq2_prime.dvd_of_dvd_pow hq2_dvd_pk)
  have hp_dvd_d2 : p ∣ d₂ := hq2_eq ▸ Nat.minFac_dvd d₂
  have hp_dvd_gcd : p ∣ Nat.gcd d₁ d₂ := Nat.dvd_gcd hp_dvd_d1 hp_dvd_d2
  rw [hcop.gcd_eq_one] at hp_dvd_gcd
  exact hp.not_dvd_one hp_dvd_gcd

/-- Explicit coprime factor pairs `(d₁, d₂)` proving none of `P₀ + 1, ..., P₀ + 62 = N₀` is a
prime power. -/
private def gapWitnesses : List (ℕ × ℕ) :=
  [ (2, 89), (3, 5), (2, 7), (1531, 6832367), (2, 3), (19, 37), (2, 5), (3, 1801),
    (2, 11), (7, 1494336269), (2, 3), (5, 23), (2, 5230176943), (3, 47), (2, 71),
    (457, 22889177), (2, 3), (13, 443), (2, 43), (3, 11), (2, 5230176947), (5, 17),
    (2, 3), (7, 79), (2, 19), (3, 3511), (2, 5), (31, 337430771), (2, 3),
    (41, 255130583), (2, 7), (3, 5), (2, 59), (211, 383), (2, 3), (8641, 1210549),
    (2, 5), (3, 7), (2, 17), (631, 1051), (2, 3), (5, 11), (2, 37), (3, 13), (2, 7),
    (107, 4337), (2, 3), (12799, 817279), (2, 5230176961), (3, 13591), (2, 617),
    (5, 7), (2, 3), (46853, 223259), (2, 2657), (3, 17), (2, 5), (23, 454797997),
    (2, 3), (757, 13818169), (2, 47), (3, 5) ]

private lemma gapWitnesses_ok :
    ∀ i : Fin 62,
      let w := gapWitnesses.getD i.1 (0, 0)
      1 < w.1 ∧ 1 < w.2 ∧ w.1 ∣ (P₀ + 1 + i.1) ∧ w.2 ∣ (P₀ + 1 + i.1) ∧
        Nat.Coprime w.1 w.2 := by
  decide

private lemma not_isPrimePow_gap {m : ℕ} (hlo : P₀ < m) (hhi : m ≤ N₀) :
    ¬ IsPrimePow m := by
  have hi : m - (P₀ + 1) < 62 := by dsimp [P₀, N₀] at hlo hhi ⊢; omega
  have hw := gapWitnesses_ok ⟨m - (P₀ + 1), hi⟩
  have hm : P₀ + 1 + (m - (P₀ + 1)) = m := by dsimp [P₀] at hlo ⊢; omega
  dsimp only at hw
  rw [hm] at hw
  exact not_isPrimePow_of_coprime_dvd hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2

private lemma largestPrimePower_N0 : largestPrimePower N₀ = P₀ := by
  unfold largestPrimePower
  set S : Set ℕ := {m | m ≤ N₀ ∧ IsPrimePow m}
  have hmem : P₀ ∈ S := ⟨by decide, prime_P0.isPrimePow⟩
  have hbdd : BddAbove S := ⟨N₀, fun _ hm => hm.1⟩
  apply le_antisymm
  · refine csSup_le ⟨P₀, hmem⟩ ?_
    intro m hm
    by_contra hgt
    push Not at hgt
    exact not_isPrimePow_gap hgt hm.1 hm.2
  · exact le_csSup hbdd hmem

private lemma distinguishedPrime_N0 : distinguishedPrime N₀ = P₀ := by
  unfold distinguishedPrime
  rw [largestPrimePower_N0]
  exact prime_P0.minFac_eq

private lemma soule_N0 : soule N₀ = 62 := by
  unfold soule
  rw [largestPrimePower_N0]
  decide

/-- Step identity for counting multiples of `d > 0` up to `m + 1`. -/
private lemma succ_div_eq_add_ite {m d : ℕ} (hd : 0 < d) :
    (m + 1) / d = m / d + if d ∣ (m + 1) then 1 else 0 := by
  by_cases h : d ∣ (m + 1)
  · simp only [h, ↓reduceIte]
    rcases h with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hq
      · exact hpos
    have hm : m = d * (q - 1) + (d - 1) := by
      have : d * q = d * (q - 1) + d := by
        calc d * q = d * (q - 1 + 1) := by congr 1; omega
          _ = d * (q - 1) + d := by rw [mul_add, mul_one]
      omega
    have h1 : (m + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
    have h2 : m / d = q - 1 := by
      rw [hm, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
    omega
  · simp only [h, ↓reduceIte, add_zero]
    have hmod_ne : (m + 1) % d ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    have hmod_lt : m % d + 1 < d := by
      have h1 : m % d < d := Nat.mod_lt m hd
      have h2 : (m + 1) % d = (m % d + 1) % d := by
        rw [Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      by_contra hge
      have heq : m % d + 1 = d := by omega
      rw [heq, Nat.mod_self] at h2
      exact hmod_ne h2
    have hm_eq : m + 1 = d * (m / d) + (m % d + 1) := by
      have := Nat.div_add_mod m d
      omega
    conv_lhs => rw [hm_eq]
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hmod_lt, add_zero]

/-- Self-contained Legendre formula for `m.factorial.factorization p`. -/
private lemma factorization_factorial_eq_sum {p b : ℕ} (hp : p.Prime) :
    ∀ m < p ^ b, m.factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, m / p ^ i := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hlt
    have hm_lt : m < p ^ b := lt_trans (Nat.lt_succ_self m) hlt
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply, ih hm_lt]
    have hsum_step :
        ∑ i ∈ Finset.Ico 1 b, (m + 1) / p ^ i =
          (∑ i ∈ Finset.Ico 1 b, m / p ^ i) +
            ∑ i ∈ Finset.Ico 1 b, if p ^ i ∣ (m + 1) then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact succ_div_eq_add_ite (pow_pos hp.pos i)
    rw [hsum_step, add_comm]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id]
    set e := (m + 1).factorization p
    have he_lt : e < b := by
      have hdvd : p ^ e ∣ m + 1 := Nat.ordProj_dvd (m + 1) p
      have hle : p ^ e ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hdvd
      have hpow_lt : p ^ e < p ^ b := lt_of_le_of_lt hle hlt
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_lt
    have hfilt : (Finset.Ico 1 b).filter (fun i => p ^ i ∣ (m + 1)) = Finset.Ico 1 (e + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hdvd_iff : p ^ i ∣ (m + 1) ↔ i ≤ e := hp.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero m)
      rw [hdvd_iff]
      omega
    rw [hfilt, Nat.card_Ico]
    omega

private lemma div_add_div_le_div {n k d : ℕ} (hk : k ≤ n) (hd : 0 < d) :
    k / d + (n - k) / d ≤ n / d := by
  have h1 := Nat.div_add_mod k d
  have h2 := Nat.div_add_mod (n - k) d
  have h3 := Nat.div_add_mod n d
  have h3m := Nat.mod_lt n hd
  have hsum : d * (k / d + (n - k) / d) ≤ n := by
    rw [mul_add]
    omega
  exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hsum)

private lemma one_le_carry_of_mod_lt {n k d : ℕ} (hk : k ≤ n) (hd : 0 < d)
    (hlt : n % d < k % d) : 1 ≤ n / d - (k / d + (n - k) / d) := by
  have hle := div_add_div_le_div hk hd
  have h1 := Nat.div_add_mod k d
  have h2 := Nat.div_add_mod (n - k) d
  have h3 := Nat.div_add_mod n d
  by_contra hlt1
  have heq : k / d + (n - k) / d = n / d := by omega
  have hmul : d * (k / d) + d * ((n - k) / d) = d * (n / d) := by
    rw [← mul_add, heq]
  omega

/-- Every binomial coefficient `C(N₀, k)` in the coprime central band of `N₀` is divisible by `9`. -/
private lemma nine_dvd_choose_N0 {k : ℕ} (hlo : 62 < k) (hhi : k < N₀ - 62)
    (hcop : Nat.Coprime N₀ k) : 9 ∣ N₀.choose k := by
  have hk_le : k ≤ N₀ := by omega
  have hp3 : Nat.Prime 3 := by norm_num
  have hch_ne : N₀.choose k ≠ 0 := (Nat.choose_pos hk_le).ne'
  have hfac_id := Nat.choose_mul_factorial_mul_factorial hk_le
  have hval : (N₀.choose k).factorization 3 + k.factorial.factorization 3 +
      (N₀ - k).factorial.factorization 3 = N₀.factorial.factorization 3 := by
    have h1 := congrArg (fun x => x.factorization 3) hfac_id
    rw [Nat.factorization_mul (mul_ne_zero hch_ne (Nat.factorial_ne_zero k))
          (Nat.factorial_ne_zero (N₀ - k)),
        Nat.factorization_mul hch_ne (Nat.factorial_ne_zero k),
        Finsupp.add_apply, Finsupp.add_apply] at h1
    exact h1
  have hN_lt : N₀ < 3 ^ 22 := by decide
  have hk_lt : k < 3 ^ 22 := lt_of_le_of_lt hk_le hN_lt
  have hnk_lt : N₀ - k < 3 ^ 22 := lt_of_le_of_lt (Nat.sub_le N₀ k) hN_lt
  rw [factorization_factorial_eq_sum hp3 N₀ hN_lt,
      factorization_factorial_eq_sum hp3 k hk_lt,
      factorization_factorial_eq_sum hp3 (N₀ - k) hnk_lt] at hval
  set carry : ℕ → ℕ := fun i => N₀ / 3 ^ i - (k / 3 ^ i + (N₀ - k) / 3 ^ i)
  have hsum_eq :
      ∑ i ∈ Finset.Ico 1 22, carry i +
        (∑ i ∈ Finset.Ico 1 22, k / 3 ^ i + ∑ i ∈ Finset.Ico 1 22, (N₀ - k) / 3 ^ i) =
      ∑ i ∈ Finset.Ico 1 22, N₀ / 3 ^ i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle := div_add_div_le_div hk_le (pow_pos (by decide : 0 < 3) i)
    dsimp only [carry]
    omega
  have hch_eq : (N₀.choose k).factorization 3 = ∑ i ∈ Finset.Ico 1 22, carry i := by omega
  have h3_ndvd : ¬ (3 ∣ k) := by
    intro h3k
    have h3g : 3 ∣ Nat.gcd N₀ k := Nat.dvd_gcd (by decide : 3 ∣ N₀) h3k
    rw [hcop.gcd_eq_one] at h3g
    omega
  have hc1 : 1 ≤ carry 1 := by
    apply one_le_carry_of_mod_lt hk_le (by decide : 0 < 3 ^ 1)
    have hmod_ne : k % 3 ≠ 0 := fun hz => h3_ndvd (Nat.dvd_of_mod_eq_zero hz)
    have hNmod : N₀ % 3 ^ 1 = 0 := by decide
    rw [hNmod]
    change 0 < k % 3
    omega
  have htwo_of_idx : ∀ j ∈ Finset.Ico 1 22, j ≠ 1 → 1 ≤ carry j →
      2 ≤ (N₀.choose k).factorization 3 := by
    intro j hj hjne hcj
    rw [hch_eq]
    have hsub : ({1, j} : Finset ℕ) ⊆ Finset.Ico 1 22 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · decide
      · exact hj
    have hsum_pair : ∑ i ∈ ({1, j} : Finset ℕ), carry i = carry 1 + carry j := by
      rw [Finset.sum_pair hjne.symm]
    have hle_sum : ∑ i ∈ ({1, j} : Finset ℕ), carry i ≤ ∑ i ∈ Finset.Ico 1 22, carry i :=
      Finset.sum_le_sum_of_subset hsub
    omega
  have h2_le : 2 ≤ (N₀.choose k).factorization 3 := by
    by_cases h6 : 3 < k % 729
    · apply htwo_of_idx 6 (by decide) (by decide)
      apply one_le_carry_of_mod_lt hk_le (by decide : 0 < 3 ^ 6)
      exact h6
    · by_cases h21 : 732 < k % 10460353203
      · apply htwo_of_idx 21 (by decide) (by decide)
        apply one_le_carry_of_mod_lt hk_le (by decide : 0 < 3 ^ 21)
        exact h21
      · exfalso
        have hmod3 : k % 3 ≠ 0 := fun hz => h3_ndvd (Nat.dvd_of_mod_eq_zero hz)
        have hk_hi : k < 10460353873 := by dsimp [N₀] at hhi; exact hhi
        have hcases : k = 730 ∨ k = 731 ∨ k = 10460353204 ∨ k = 10460353205 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · have h5 : 5 ∣ Nat.gcd N₀ 730 := Nat.dvd_gcd (by decide) (by decide)
          rw [hcop.gcd_eq_one] at h5; omega
        · have h43 : 43 ∣ Nat.gcd N₀ 731 := Nat.dvd_gcd (by decide) (by decide)
          rw [hcop.gcd_eq_one] at h43; omega
        · have h43 : 43 ∣ Nat.gcd N₀ 10460353204 := Nat.dvd_gcd (by decide) (by decide)
          rw [hcop.gcd_eq_one] at h43; omega
        · have h5 : 5 ∣ Nat.gcd N₀ 10460353205 := Nat.dvd_gcd (by decide) (by decide)
          rw [hcop.gcd_eq_one] at h5; omega
  have h3sq : 3 ^ 2 ∣ N₀.choose k := (hp3.pow_dvd_iff_le_factorization hch_ne).mpr h2_le
  simpa using h3sq

private lemma nine_dvd_gcdCoprimeBand_N0 : 9 ∣ gcdCoprimeBand N₀ := by
  unfold gcdCoprimeBand
  rw [soule_N0]
  refine Finset.dvd_gcd fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hk
  exact nine_dvd_choose_N0 hk.1.1 hk.1.2 hk.2

end DisproofAux

/-- Explicit counterexample to `gcdCoprimeBand_odd` at `n = 3^21 + 3^6 + 3 = 10460353935`. -/
theorem exists_counterexample_gcdCoprimeBand_odd :
    ∃ n : ℕ, 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  refine ⟨N₀, by decide, ⟨5230176967, by decide⟩,
    not_isPrimePow_of_coprime_dvd (d₁ := 3) (d₂ := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro heq
  have h9 : 9 ∣ N₀ * distinguishedPrime N₀ := heq ▸ nine_dvd_gcdCoprimeBand_N0
  rw [distinguishedPrime_N0] at h9
  have hmod : (N₀ * P₀) % 9 = 3 := by decide
  have h0 : (N₀ * P₀) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
  omega

/--
Disproof of Chan-Liang Chung's odd-integer conjecture (`gcdCoprimeBand_odd`):
it is NOT true that for every odd non-prime-power `n > 2`,
`gcdCoprimeBand n = n * distinguishedPrime n`.
Counterexample: `n = 3^21 + 3^6 + 3 = 10460353935`.
-/
theorem not_gcdCoprimeBand_odd :
    ¬ ∀ (n : ℕ), 2 < n → Odd n → ¬ IsPrimePow n →
      gcdCoprimeBand n = n * distinguishedPrime n := by
  intro hall
  rcases exists_counterexample_gcdCoprimeBand_odd with ⟨n, hn, hodd, hpp, hne⟩
  exact hne (hall n hn hodd hpp)

end Arxiv.«2612.11603»
