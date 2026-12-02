/-
Copyright 2026 liuhua.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import OeisA224Ordowski.PrimePow

/-!
# Solved cases of Ordowski's conjecture

Thomas Ordowski conjectured (OEIS A000224, 2017) that for $n > 1$,
$n^2 \equiv 1 \pmod{a(n)(a(n) - 1)}$ if and only if $n$ is an odd prime. This file proves the
forward implication, and the equivalence for even $n$, for prime powers and for products of two
distinct primes.
-/

@[expose] public section

namespace SquaresMod

/-- The finite search used for `ordowski_prime_mul_prime`. For `2 ≤ u < 32`, the divisors
`v > u` of `4u(u - 1)` are enumerated through their cofactors `w = 4u(u - 1) / v < 4(u - 1)`:
1860 pairs `(u, w)` in all, checked by the kernel. -/
theorem not_modEq_of_lt_32 {u v : ℕ} (hu : u < 32) (hu2 : 2 ≤ u) (huv : u < v)
    (hvd : v ∣ 4 * u * (u - 1)) :
    ¬ ((2 * u - 1) * (2 * v - 1)) ^ 2 ≡ 1 [MOD u * v * (u * v - 1)] := by
  have key : ((List.range 32).all fun u ↦ (List.range (4 * (u - 1))).all fun w ↦
      let v := 4 * u * (u - 1) / w
      4 * u * (u - 1) % w != 0 || v ≤ u ||
        ((2 * u - 1) * (2 * v - 1)) ^ 2 % (u * v * (u * v - 1)) !=
          1 % (u * v * (u * v - 1))) = true := by
    decide +kernel
  obtain ⟨w, hw⟩ := hvd
  have hpos : 0 < 4 * u * (u - 1) := Nat.mul_pos (by omega) (by omega)
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h ↦ by rw [h, Nat.mul_zero] at hw; omega
  have hwlt : w < 4 * (u - 1) := by
    refine Nat.lt_of_mul_lt_mul_left (a := v) ?_
    rw [← hw]
    calc 4 * u * (u - 1) = u * (4 * (u - 1)) := by ring
      _ < v * (4 * (u - 1)) := Nat.mul_lt_mul_of_pos_right huv (by omega)
  have hmod : 4 * u * (u - 1) % w = 0 := by rw [hw, Nat.mul_mod_left]
  have hdiv : 4 * u * (u - 1) / w = v := by rw [hw, Nat.mul_div_cancel _ hw0]
  simp only [List.all_eq_true, List.mem_range] at key
  have := key u hu w hwlt
  simp only [hdiv, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  intro h
  rw [Nat.ModEq] at h
  omega

/-- The case $n = pq$ with $p = 2u - 1 < q = 2v - 1$ odd primes, where $a(n) = uv$. -/
theorem not_modEq_of_lt {u v : ℕ} (hu : 2 ≤ u) (huv : u < v) :
    ¬ ((2 * u - 1) * (2 * v - 1)) ^ 2 ≡ 1 [MOD u * v * (u * v - 1)] := by
  intro h
  have huv1 : 1 ≤ u * v := by nlinarith
  have hd := Nat.modEq_iff_dvd.mp h.symm
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * u), Nat.cast_sub (by omega : 1 ≤ 2 * v),
    Nat.cast_sub huv1] at hd
  have hR : (u * v * (u * v - 1) : ℤ) ∣
      24 * (u * v) - 16 * (u * v) * (u + v) + 4 * (u + v) ^ 2 - 4 * (u + v) := by
    have := dvd_sub hd (dvd_mul_left (u * v * (u * v - 1) : ℤ) 16)
    rwa [show ((2 * (u : ℤ) - 1) * (2 * v - 1)) ^ 2 - 1 - 16 * (u * v * (u * v - 1)) =
      24 * (u * v) - 16 * (u * v) * (u + v) + 4 * (u + v) ^ 2 - 4 * (u + v) by ring] at this
  have hu' : (2 : ℤ) ≤ u := by exact_mod_cast hu
  have huv' : (u : ℤ) + 1 ≤ v := by exact_mod_cast huv
  rcases le_or_gt (16 * (u + v)) (u * v + 22) with hbig | hsmall
  · have hbig' : (16 * (u + v) : ℤ) ≤ u * v + 22 := by exact_mod_cast hbig
    have hpos : 0 <
        -(24 * (u * v) - 16 * (u * v) * (u + v) + 4 * (u + v) ^ 2 - 4 * (u + v) : ℤ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr huv')]
    have := Int.le_of_dvd hpos (dvd_neg.mpr hR)
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ u * v + 23 - 16 * (u + v) by linarith)
      (by positivity : (0 : ℤ) ≤ u * v)]
  · have hu31 : u < 32 := by nlinarith
    have hvZ : (v : ℤ) ∣ 4 * u * (u - 1) := by
      have h1 : (v : ℤ) ∣ ((2 * u - 1) * (2 * v - 1)) ^ 2 - 1 :=
        (show (v : ℤ) ∣ u * v * (u * v - 1) from ⟨u * (u * v - 1), by ring⟩).trans hd
      have := dvd_sub h1 (dvd_mul_left (v : ℤ) (4 * (v - 1) * (2 * u - 1) ^ 2))
      rwa [show ((2 * (u : ℤ) - 1) * (2 * v - 1)) ^ 2 - 1 - 4 * (v - 1) * (2 * u - 1) ^ 2 * v =
        4 * u * (u - 1) by ring] at this
    have hvd : v ∣ 4 * u * (u - 1) := by
      have := hvZ
      rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ u)] at this
      exact_mod_cast this
    exact not_modEq_of_lt_32 hu31 hu huv hvd h

/-- If $p$ is an odd prime, then $p^2 \equiv 1 \pmod{a(p)(a(p)-1)}$. This is the forward
implication of the conjecture. -/
theorem ordowski_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ^ 2 ≡ 1 [MOD a p * (a p - 1)] := by
  have h := two_mul_a_prime hp hp2
  have h1 : 1 ≤ a p := by have := hp.two_le; omega
  refine ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mpr ⟨4, ?_⟩).symm
  zify [h1, Nat.one_le_pow 2 p hp.pos] at h ⊢
  linear_combination (-(↑p + 2 * ↑(a p) - 1 : ℤ)) * h

/-- The conjecture holds for every even $n$. -/
theorem ordowski_even {n : ℕ} (hn : Even n) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  refine iff_of_false (fun h ↦ h.2 (h.1.even_iff.mp hn)) fun h ↦ ?_
  have h2 := Nat.ModEq.of_dvd (even_iff_two_dvd.mp (Nat.even_mul_pred_self (a n))) h
  have : n ^ 2 % 2 = 0 := Nat.even_iff.mp ((Nat.even_pow' two_ne_zero).mpr hn)
  rw [Nat.ModEq, this] at h2
  omega

/-- The conjecture holds for every prime power $n = p^k$ with $k \ge 1$. -/
theorem ordowski_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p ^ k).Prime ∧ p ^ k ≠ 2) ↔ (p ^ k) ^ 2 ≡ 1 [MOD a (p ^ k) * (a (p ^ k) - 1)] := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact ordowski_even ((Nat.even_pow' (by omega)).mpr even_two)
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · rw [pow_one]
    exact ⟨fun h ↦ ordowski_odd_prime h.1 h.2, fun _ ↦ ⟨hp, hp2⟩⟩
  refine iff_of_false (fun h ↦ by have := Nat.Prime.eq_one_of_pow h.1; omega) fun h ↦ ?_
  have hform := two_mul_succ_mul_a_prime_pow hp hp2 k
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨B, hB⟩ : ∃ B, a (p ^ k) = B + 1 := ⟨a (p ^ k) - 1, by
    have : 0 < 2 * (p + 1) * a (p ^ k) := by rw [hform]; positivity
    have := Nat.pos_of_mul_pos_left this
    omega⟩
  rw [hB, Nat.add_sub_cancel] at h
  rw [hB] at hform
  have h1 : 1 ≤ (p ^ k) ^ 2 := Nat.one_le_pow _ _ (pow_pos hp.pos k)
  have hdvd : B ∣ (p ^ k) ^ 2 - 1 :=
    (Nat.modEq_iff_dvd' h1).mp (h.of_dvd (dvd_mul_left B (B + 1))).symm
  rcases Nat.even_or_odd k with hke | hko
  · -- For even `k`, `p` divides `a (p ^ k) - 1`, which divides `p ^ (2 * k) - 1`.
    simp only [hke, ↓reduceIte] at hform
    have hpB : p ∣ B := by
      have hcop : p.Coprime (2 * (p + 1)) :=
        Nat.Coprime.mul_right ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
          (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p))
      refine hcop.dvd_of_dvd_mul_left ((Nat.dvd_add_left (dvd_refl p)).mp ?_)
      have : 2 * (p + 1) * B + p = p * p ^ k := by
        zify at hform ⊢
        linear_combination hform
      rw [this]
      exact dvd_mul_right p _
    have := Nat.dvd_sub (dvd_pow (dvd_pow_self p (by omega : k ≠ 0)) two_ne_zero)
      (hpB.trans hdvd)
    rw [Nat.sub_sub_self h1] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · -- For odd `k`, `a (p ^ k) - 1` divides `p ^ 2 - 1` but is larger.
    simp only [Nat.not_even_iff_odd.mpr hko, ↓reduceIte] at hform
    have hk3 : 3 ≤ k := by obtain ⟨j, rfl⟩ := hko; omega
    have h1' : (B : ℤ) ∣ (p : ℤ) ^ (k + 1) - 1 :=
      ⟨2 * (p + 1), by zify at hform; linear_combination (-1 : ℤ) * hform⟩
    have h2' : (B : ℤ) ∣ (p : ℤ) ^ (2 * k) - 1 := by
      have := Int.natCast_dvd_natCast.mpr hdvd
      rw [Nat.cast_sub h1] at this
      push_cast at this
      rwa [← pow_mul, mul_comm] at this
    have h3 : (B : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
      have := dvd_sub (h1'.mul_right ((p : ℤ) ^ (k + 1) + 1)) (h2'.mul_left ((p : ℤ) ^ 2))
      rwa [show ((p : ℤ) ^ (k + 1) - 1) * ((p : ℤ) ^ (k + 1) + 1) -
        (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * k) - 1) = (p : ℤ) ^ 2 - 1 by ring] at this
    have hle : (B : ℤ) ≤ (p : ℤ) ^ 2 - 1 := Int.le_of_dvd (by nlinarith) h3
    have hpk : (p : ℤ) ^ 4 ≤ (p : ℤ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_cast; omega) (by omega)
    have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    zify at hform
    nlinarith [mul_le_mul_of_nonneg_left (show (B : ℤ) + 1 ≤ (p : ℤ) ^ 2 by linarith)
      (by positivity : (0 : ℤ) ≤ 2 * (p + 1)),
      mul_le_mul_of_nonneg_right hp3' (by positivity : (0 : ℤ) ≤ (p : ℤ) ^ 3),
      mul_le_mul_of_nonneg_right hp3' (by positivity : (0 : ℤ) ≤ (p : ℤ) ^ 2)]

/-- The conjecture holds for every product $n = pq$ of two distinct primes. -/
theorem ordowski_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ((p * q).Prime ∧ p * q ≠ 2) ↔ (p * q) ^ 2 ≡ 1 [MOD a (p * q) * (a (p * q) - 1)] := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact ordowski_even (even_two_mul q)
  rcases eq_or_ne q 2 with rfl | hq2
  · exact ordowski_even (even_two.mul_left p)
  refine iff_of_false (fun h ↦ Nat.not_prime_mul hp.ne_one hq.ne_one h.1) fun h ↦ ?_
  rw [a_mul ((Nat.coprime_primes hp hq).mpr hpq)] at h
  have hu := two_mul_a_prime hp hp2
  have hv := two_mul_a_prime hq hq2
  have h2p := hp.two_le
  have h2q := hq.two_le
  rcases lt_or_gt_of_ne (show a p ≠ a q by omega) with hlt | hlt
  · refine not_modEq_of_lt (by omega) hlt ?_
    rwa [show 2 * a p - 1 = p by omega, show 2 * a q - 1 = q by omega]
  · refine not_modEq_of_lt (by omega) hlt ?_
    rwa [show 2 * a q - 1 = q by omega, show 2 * a p - 1 = p by omega, mul_comm q p,
      mul_comm (a q) (a p)]

end SquaresMod
