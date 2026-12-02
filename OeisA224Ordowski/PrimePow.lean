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

public import OeisA224Ordowski.Basic

/-!
# The number of squares modulo prime powers

Closed forms for `SquaresMod.a` at prime powers: $a(p) = (p + 1) / 2$ and
$a(p^k) = \lfloor p^{k+1} / (2p + 2) \rfloor + 1$ for an odd prime $p$, and
$a(2^k) = \lfloor 2^k / 6 \rfloor + 2$ for $k \ge 1$. The squares modulo $p^m$ are split into
those prime to $p$, counted with the kernel of squaring on the unit group (whose elements are
the square roots of $1$), and those divisible by $p$, which are $p^2$ times the squares modulo
$p^{m-2}$.
-/

@[expose] public section

namespace SquaresMod

open Finset

/-- Modulo a power of an odd prime, the square roots of $1$ are $\pm 1$. -/
theorem sq_eq_one_iff_odd {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (x : ZMod (p ^ m)) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
  have h' : (p : ℤ) ^ m ∣ (y - 1) * (y + 1) := by
    have : (((y - 1) * (y + 1) : ℤ) : ZMod (p ^ m)) = 0 := by
      push_cast
      linear_combination h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact_mod_cast this
  by_cases h1 : (p : ℤ) ∣ y - 1
  · left
    have h2 : ¬ (p : ℤ) ∣ y + 1 := fun h2 ↦ by
      have h3 : (p : ℤ) ∣ 2 := by
        have := dvd_sub h2 h1
        rwa [show y + 1 - (y - 1) = (2 : ℤ) by ring] at this
      have := Int.le_of_dvd two_pos h3
      have := hp.two_le
      omega
    have : ((y - 1 : ℤ) : ZMod (p ^ m)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hpZ.pow_dvd_of_dvd_mul_right m h2 h'
    push_cast at this
    exact sub_eq_zero.mp this
  · right
    have : ((y + 1 : ℤ) : ZMod (p ^ m)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hpZ.pow_dvd_of_dvd_mul_left m h1 h'
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this

/-- Modulo $2^{m+3}$, the square roots of $1$ are $\pm 1$ and $\pm(1 + 2^{m+2})$. -/
theorem sq_eq_one_iff_two_pow (m : ℕ) (x : ZMod (2 ^ (m + 3))) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 ∨ x = 1 + 2 ^ (m + 2) ∨
      x = -(1 + 2 ^ (m + 2) : ZMod (2 ^ (m + 3))) := by
  have h0 : (2 : ZMod (2 ^ (m + 3))) ^ (m + 3) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (m + 3))
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
    have hcast : ∀ c : ℤ, (2 : ℤ) ^ (m + 3) ∣ y - c → (y : ZMod (2 ^ (m + 3))) = c :=
      fun c hc ↦ by
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast hc
    have h' : (2 : ℤ) ^ (m + 3) ∣ (y - 1) * (y + 1) := by
      have : (((y - 1) * (y + 1) : ℤ) : ZMod (2 ^ (m + 3))) = 0 := by
        push_cast
        linear_combination h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      exact_mod_cast this
    obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t + 1 := by
      refine ⟨y / 2, ?_⟩
      have : (2 : ℤ) ∣ (y - 1) * (y + 1) := (dvd_pow_self 2 (by omega)).trans h'
      rcases Int.prime_two.dvd_or_dvd this with h2 | h2 <;> omega
    have h4 : (2 : ℤ) ^ (m + 1) ∣ t * (t + 1) := by
      rw [show (2 * t + 1 - 1) * (2 * t + 1 + 1) = t * (t + 1) * 2 ^ 2 by ring,
        show (2 : ℤ) ^ (m + 3) = 2 ^ (m + 1) * 2 ^ 2 by ring] at h'
      exact (mul_dvd_mul_iff_right (by norm_num)).mp h'
    rcases Int.emod_two_eq_zero_or_one t with ht | ht
    · obtain ⟨j, rfl⟩ := Int.prime_two.pow_dvd_of_dvd_mul_right (m + 1) (by omega) h4
      rcases Int.emod_two_eq_zero_or_one j with hj | hj
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
        left
        exact_mod_cast hcast 1 ⟨i, by ring⟩
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
        right; right; left
        exact_mod_cast hcast (1 + 2 ^ (m + 2)) ⟨i, by ring⟩
    · obtain ⟨j, hj⟩ := Int.prime_two.pow_dvd_of_dvd_mul_left (m + 1) (by omega) h4
      rcases Int.emod_two_eq_zero_or_one j with hj2 | hj2
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
        right; left
        exact_mod_cast hcast (-1) ⟨i, by linear_combination 2 * hj⟩
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
        right; right; right
        rw [hcast (-(1 + 2 ^ (m + 2))) ⟨i + 1, by linear_combination 2 * hj⟩]
        push_cast
        ring
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_pow 2
    · exact neg_one_sq
    · linear_combination (1 + (2 : ZMod (2 ^ (m + 3))) ^ (m + 1)) * h0
    · linear_combination (1 + (2 : ZMod (2 ^ (m + 3))) ^ (m + 1)) * h0

/-- The squares modulo $p^m$ that are prime to $p$, counted with the kernel of squaring on the
unit group. -/
theorem card_filter_not_dvd_mul {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    #(((range (p ^ m)).image fun k ↦ k ^ 2 % p ^ m).filter (¬ p ∣ ·)) *
      ((powMonoidHom 2 : (ZMod (p ^ m))ˣ →* (ZMod (p ^ m))ˣ).ker :
        Set (ZMod (p ^ m))ˣ).ncard = p ^ (m - 1) * (p - 1) := by
  have := NeZero.of_pos (pow_pos hp.pos m)
  have hcop : ∀ k : ℕ, k.Coprime (p ^ m) ↔ ¬ p ∣ k := fun k ↦ by
    rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hm), Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
  have h1 : ((range (p ^ m)).image fun k ↦ k ^ 2 % p ^ m).filter (¬ p ∣ ·) =
      (univ.image fun u : (ZMod (p ^ m))ˣ ↦ u ^ 2).image
        fun u : (ZMod (p ^ m))ˣ ↦ (u : ZMod (p ^ m)).val := by
    ext s
    simp only [mem_filter, mem_image, mem_range, mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, -, rfl⟩, hs⟩
      have hk : k.Coprime (p ^ m) := (hcop k).mpr fun hpk ↦
        hs ((Nat.dvd_mod_iff (dvd_pow_self p hm)).mpr (dvd_pow hpk two_ne_zero))
      exact ⟨_, ⟨ZMod.unitOfCoprime k hk, rfl⟩, by
        rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ZMod.val_natCast]⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨⟨(u : ZMod (p ^ m)).val, ZMod.val_lt _, ?_⟩, ?_⟩
      · rw [Units.val_pow_eq_pow_val, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
      · exact (hcop _).mp (ZMod.val_coe_unit_coprime (u ^ 2))
  rw [h1, card_image_of_injective _ fun u v huv ↦ Units.ext (ZMod.val_injective _ huv)]
  let f : (ZMod (p ^ m))ˣ →* (ZMod (p ^ m))ˣ := powMonoidHom 2
  have hrange : (f.range : Set (ZMod (p ^ m))ˣ) =
      ((univ.image fun u : (ZMod (p ^ m))ˣ ↦ u ^ 2 : Finset _) : Set (ZMod (p ^ m))ˣ) := by
    rw [MonoidHom.coe_range, coe_image, coe_univ, Set.image_univ]
    rfl
  have key := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, ← SetLike.coe_sort_coe, ← SetLike.coe_sort_coe f.range,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, hrange, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hm)] at key
  exact (mul_comm _ _).trans key

theorem two_mul_card_filter_not_dvd {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : m ≠ 0) :
    2 * #(((range (p ^ m)).image fun k ↦ k ^ 2 % p ^ m).filter (¬ p ∣ ·)) =
      p ^ (m - 1) * (p - 1) := by
  have : Fact (2 < p ^ m) :=
    ⟨lt_of_lt_of_le (by have := hp.two_le; omega) (Nat.le_self_pow hm p)⟩
  have hker : ((powMonoidHom 2 : (ZMod (p ^ m))ˣ →* (ZMod (p ^ m))ˣ).ker :
      Set (ZMod (p ^ m))ˣ) = {1, -1} := by
    ext u
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      Units.val_neg]
    exact sq_eq_one_iff_odd hp hp2 _
  have := card_filter_not_dvd_mul hp hm
  rwa [hker, Set.ncard_pair fun h ↦ ZMod.neg_one_ne_one (congrArg Units.val h).symm,
    mul_comm] at this

theorem card_filter_odd_two_pow (m : ℕ) :
    #(((range (2 ^ (m + 3))).image fun k ↦ k ^ 2 % 2 ^ (m + 3)).filter (¬ 2 ∣ ·)) =
      2 ^ m := by
  have hw : (1 + 2 ^ (m + 2)).Coprime (2 ^ (m + 3)) := by
    rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_two_right]
    exact ⟨2 ^ (m + 1), by ring⟩
  let w := ZMod.unitOfCoprime _ hw
  have hwv : (w : ZMod (2 ^ (m + 3))) = 1 + 2 ^ (m + 2) := by
    simp [w, ZMod.coe_unitOfCoprime]
  have hker : ((powMonoidHom 2 : (ZMod (2 ^ (m + 3)))ˣ →* (ZMod (2 ^ (m + 3)))ˣ).ker :
      Set (ZMod (2 ^ (m + 3)))ˣ) = {1, -1, w, -w} := by
    ext u
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      Units.val_neg, hwv]
    exact sq_eq_one_iff_two_pow m _
  have h0 : (2 : ZMod (2 ^ (m + 3))) ^ (m + 3) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (m + 3))
  have hpow : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by ring
  have h4 : 4 ≤ 2 ^ (m + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right two_pos (by omega)
  have hne (c : ℕ) (hc0 : 0 < c) (hc : c < 2 ^ (m + 3)) : (c : ZMod (2 ^ (m + 3))) ≠ 0 :=
    fun h ↦ absurd (Nat.le_of_dvd hc0 ((ZMod.natCast_eq_zero_iff c _).mp h)) (by omega)
  have hval {u v : (ZMod (2 ^ (m + 3)))ˣ} (h : u = v) : (u : ZMod (2 ^ (m + 3))) = v :=
    congrArg Units.val h
  have hcard : ({1, -1, w, -w} : Set (ZMod (2 ^ (m + 3)))ˣ).ncard = 4 := by
    have h2 := hne 2 (by omega) (by omega)
    have hm2 := hne (2 ^ (m + 2)) (by omega) (by omega)
    have h2m2 := hne (2 + 2 ^ (m + 2)) (by omega) (by omega)
    push_cast at h2 hm2 h2m2
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair fun h ↦ h2 (by
      have := hval h; push_cast [hwv] at this; linear_combination this - h0)]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ h2m2 ?_, fun h ↦ hm2 ?_⟩ <;> have := hval h <;>
        push_cast [hwv] at this
      · linear_combination -this
      · linear_combination this
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ h2 ?_, fun h ↦ hm2 ?_, fun h ↦ h2m2 ?_⟩ <;> have := hval h <;>
        push_cast [hwv] at this
      · linear_combination this
      · linear_combination -this
      · linear_combination this
  have := card_filter_not_dvd_mul Nat.prime_two (m := m + 3) (by omega)
  rw [hker, hcard, show m + 3 - 1 = m + 2 by omega,
    show 2 ^ (m + 2) * (2 - 1) = 2 ^ m * 4 by norm_num [pow_add]] at this
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) this

/-- The squares modulo $p^{m+2}$ that are divisible by $p$ are $p^2$ times the squares
modulo $p^m$. -/
theorem card_filter_dvd {p : ℕ} (hp : p.Prime) (m : ℕ) :
    #(((range (p ^ (m + 2))).image fun k ↦ k ^ 2 % p ^ (m + 2)).filter (p ∣ ·)) =
      a (p ^ m) := by
  have hpow : p ^ (m + 2) = p ^ 2 * p ^ m := by ring
  have h : ((range (p ^ (m + 2))).image fun k ↦ k ^ 2 % p ^ (m + 2)).filter (p ∣ ·) =
      ((range (p ^ m)).image fun k ↦ k ^ 2 % p ^ m).image (p ^ 2 * ·) := by
    ext s
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨⟨k, -, rfl⟩, hs⟩
      obtain ⟨j, rfl⟩ := hp.dvd_of_dvd_pow
        ((Nat.dvd_mod_iff (dvd_pow_self p (by omega : m + 2 ≠ 0))).mp hs)
      exact ⟨j ^ 2 % p ^ m, ⟨j % p ^ m, Nat.mod_lt _ (pow_pos hp.pos m),
        (Nat.pow_mod j 2 _).symm⟩, by rw [hpow, mul_pow, Nat.mul_mod_mul_left]⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨⟨p * j, ?_, by rw [hpow, mul_pow, Nat.mul_mod_mul_left]⟩,
        dvd_mul_of_dvd_left (dvd_pow_self p two_ne_zero) _⟩
      calc p * j < p * p ^ m := (Nat.mul_lt_mul_left hp.pos).mpr hj
        _ ≤ p ^ (m + 2) := by
          rw [hpow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero p)
  rw [h, card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero 2 hp.ne_zero)),
    a_of_ne_zero (pow_ne_zero m hp.ne_zero)]

theorem two_mul_a_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 * a p = p + 1 := by
  have h := two_mul_card_filter_not_dvd hp hp2 one_ne_zero
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul] at h
  have h0 : ((range p).image fun k ↦ k ^ 2 % p).filter (p ∣ ·) = {0} := by
    ext s
    simp only [mem_filter, mem_image, mem_range, mem_singleton]
    constructor
    · rintro ⟨⟨k, -, rfl⟩, hs⟩
      exact Nat.eq_zero_of_dvd_of_lt hs (Nat.mod_lt _ hp.pos)
    · rintro rfl
      exact ⟨⟨0, hp.pos, by simp⟩, dvd_zero p⟩
  rw [a_of_ne_zero hp.ne_zero, ← card_filter_add_card_filter_not (p ∣ ·), h0, mul_add, h,
    card_singleton]
  have := hp.two_le
  omega

/-- For an odd prime $p$, $a(p) = (p + 1) / 2$. -/
theorem a_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : a p = (p + 1) / 2 := by
  have := two_mul_a_prime hp hp2
  omega

theorem two_mul_succ_mul_a_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    2 * (p + 1) * a (p ^ k) = p ^ (k + 1) + if Even k then p + 2 else 2 * p + 1 := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero, a_one, Even.zero, ↓reduceIte]
    ring
  | one =>
    rw [pow_one, mul_comm 2 (p + 1), mul_assoc, two_mul_a_prime hp hp2]
    simp only [Nat.not_even_one, ↓reduceIte]
    ring
  | more k ih _ =>
    have h : 2 * a (p ^ (k + 2)) = 2 * a (p ^ k) + p ^ (k + 1) * (p - 1) := by
      rw [a_of_ne_zero (pow_ne_zero _ hp.ne_zero), ← card_filter_add_card_filter_not (p ∣ ·),
        mul_add, card_filter_dvd hp k, two_mul_card_filter_not_dvd hp hp2 (by omega),
        show k + 2 - 1 = k + 1 by omega]
    have hev : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
    simp only [hev]
    zify [hp.one_le] at h ih ⊢
    linear_combination (↑p + 1 : ℤ) * h + ih

/-- For an odd prime $p$, $a(p^k) = \lfloor p^{k+1} / (2p + 2) \rfloor + 1$. -/
theorem a_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    a (p ^ k) = p ^ (k + 1) / (2 * p + 2) + 1 := by
  have h := two_mul_succ_mul_a_prime_pow hp hp2 k
  have hc : 1 ≤ (if Even k then p + 2 else 2 * p + 1) ∧
      (if Even k then p + 2 else 2 * p + 1) ≤ 2 * p + 1 := by
    have := hp.two_le
    split_ifs <;> omega
  obtain ⟨B, hB⟩ : ∃ B, a (p ^ k) = B + 1 := ⟨a (p ^ k) - 1, by
    have : 0 < 2 * (p + 1) * a (p ^ k) := by rw [h]; positivity
    have := Nat.pos_of_mul_pos_left this
    omega⟩
  rw [hB] at h ⊢
  rw [Nat.div_eq_of_lt_le (k := B)] <;> nlinarith

/-- The squares modulo $2^{m+3}$: half of them are even. -/
theorem a_two_pow_add_three (m : ℕ) : a (2 ^ (m + 3)) = a (2 ^ (m + 1)) + 2 ^ m := by
  have h := card_filter_dvd Nat.prime_two (m + 1)
  rw [show m + 1 + 2 = m + 3 by omega] at h
  rw [a_of_ne_zero (pow_ne_zero _ two_ne_zero), ← card_filter_add_card_filter_not (2 ∣ ·), h,
    card_filter_odd_two_pow]

theorem six_mul_a_two_pow (n : ℕ) :
    6 * a (2 ^ (n + 1)) = 2 ^ (n + 1) + if Even (n + 1) then 8 else 10 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    have hev : Even (n + 2 + 1) ↔ Even (n + 1) := by simp [Nat.even_add]
    simp only [hev]
    rw [show n + 2 + 1 = n + 3 by omega, a_two_pow_add_three, mul_add, ih]
    ring

/-- For $k \ge 1$, $a(2^k) = \lfloor 2^k / 6 \rfloor + 2$. -/
theorem a_two_pow {k : ℕ} (hk : k ≠ 0) : a (2 ^ k) = 2 ^ k / 6 + 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have h := six_mul_a_two_pow n
  have hc : 8 ≤ (if Even (n + 1) then 8 else 10) ∧ (if Even (n + 1) then 8 else 10) ≤ 10 := by
    split_ifs <;> omega
  obtain ⟨B, hB⟩ : ∃ B, a (2 ^ (n + 1)) = B + 2 := ⟨a (2 ^ (n + 1)) - 2, by
    have : 0 < 2 ^ (n + 1) := by positivity
    omega⟩
  rw [hB] at h ⊢
  rw [Nat.div_eq_of_lt_le (k := B)] <;> omega

end SquaresMod
