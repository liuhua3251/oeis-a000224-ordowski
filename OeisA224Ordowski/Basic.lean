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

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# The number of squares modulo `n`

`SquaresMod.a n` is the number of squares modulo `n` (OEIS A000224), with the same body as
`OeisA224.a` in `Challenge.lean`. This file proves that it counts the squares of `ZMod n` and
that it is multiplicative (Chinese remainder theorem).
-/

@[expose] public section

namespace SquaresMod

open Finset

/-- The number of squares modulo $n$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

theorem a_of_ne_zero {n : ℕ} (hn : n ≠ 0) : a n = #((range n).image fun k ↦ k ^ 2 % n) := by
  simp only [a, hn, ↓reduceIte]

/-- For $n \ne 0$, $a(n)$ is the number of squares in `ZMod n`. -/
theorem a_eq_card_image_sq (n : ℕ) [NeZero n] :
    a n = #(univ.image fun x : ZMod n ↦ x ^ 2) := by
  rw [a_of_ne_zero (NeZero.ne n), ← card_image_of_injective _ (ZMod.val_injective n), image_image]
  congr 1
  ext r
  simp only [mem_image, mem_range, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, by rw [← Nat.cast_pow, ZMod.val_natCast]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, ZMod.val_lt x, by
      rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩

/-- The sequence is multiplicative, by the Chinese remainder theorem. -/
theorem a_mul {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
  rcases m.eq_zero_or_pos with rfl | hm
  · obtain rfl := (Nat.coprime_zero_left n).mp h
    decide
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl := (Nat.coprime_zero_right m).mp h
    decide
  have := NeZero.of_pos hm
  have := NeZero.of_pos hn
  have := NeZero.of_pos (Nat.mul_pos hm hn)
  let e := ZMod.chineseRemainder h
  rw [a_eq_card_image_sq, a_eq_card_image_sq, a_eq_card_image_sq, ← card_product,
    ← card_image_of_injective _ e.injective, image_image]
  have he : (e ∘ fun x ↦ x ^ 2) = (fun y ↦ y ^ 2) ∘ e := funext fun x ↦ map_pow e x 2
  rw [he, ← image_image, image_univ_of_surjective e.surjective]
  congr 1
  ext ⟨x, y⟩
  simp [Prod.pow_mk]

theorem a_one : a 1 = 1 := by decide

end SquaresMod
