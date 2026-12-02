/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 liuhua.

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

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# OEIS A000224: solved cases of Ordowski's conjecture (statement)

[A000224](https://oeis.org/A000224) counts the squares modulo $n$. Thomas Ordowski conjectured
(OEIS A000224, Apr 13 2025) that for $n > 1$, $n^2 \equiv 1 \pmod{a(n)(a(n)-1)}$ if and only if
$n$ is an odd prime. In `google-deepmind/formal-conjectures` the conjecture is
`OeisA224.conjecture` (`research open`). This file states three closed forms for $a$ at prime
powers and four solved cases of the conjecture: the forward implication, and the equivalence for
even $n$, for prime powers and for products of two distinct primes.

The definition `a` is copied verbatim from `FormalConjectures/OEIS/224.lean` of
`google-deepmind/formal-conjectures` (main, commit `77fb06af`). The seven theorems are copied
verbatim, with their docstrings, from that file on branch `oeis-224` of
`liuhua3251/formal-conjectures` (commit `7b1b2539`), which records them with `sorry` and is
proposed upstream; only the formal-conjectures attributes (`category` and `AMS`) are omitted.

*References:*
- [A000224](https://oeis.org/A000224)
-/

namespace OeisA224

/-- The number of squares modulo $n$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

/-- For an odd prime $p$, $a(p) = (p + 1) / 2$: the squares modulo $p$ are $0$ and the
$(p - 1) / 2$ quadratic residues. -/
theorem a_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : a p = (p + 1) / 2 := by
  sorry

/-- For an odd prime $p$ and every $k$, $a(p^k) = \lfloor p^{k+1} / (2p + 2) \rfloor + 1$
(David W. Wilson, OEIS A000224). -/
theorem a_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    a (p ^ k) = p ^ (k + 1) / (2 * p + 2) + 1 := by
  sorry

/-- For $k \ge 1$, $a(2^k) = \lfloor 2^k / 6 \rfloor + 2$ (David W. Wilson, OEIS A000224). -/
theorem a_two_pow {k : ℕ} (hk : k ≠ 0) : a (2 ^ k) = 2 ^ k / 6 + 2 := by
  sorry

/-- If $p$ is an odd prime, then $p^2 \equiv 1 \pmod{a(p)(a(p)-1)}$, since
$a(p)(a(p)-1) = (p^2 - 1) / 4$. This is the forward implication of the conjecture. -/
theorem conjecture.variants.odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ^ 2 ≡ 1 [MOD a p * (a p - 1)] := by
  sorry

/-- The conjecture holds for every even $n$: both sides are false, since $n^2$ and
$a(n)(a(n)-1)$ are even. -/
theorem conjecture.variants.even {n : ℕ} (hn : Even n) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  sorry

/-- The conjecture holds for every prime power $n = p^k$ with $k \ge 1$. -/
theorem conjecture.variants.prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p ^ k).Prime ∧ p ^ k ≠ 2) ↔ (p ^ k) ^ 2 ≡ 1 [MOD a (p ^ k) * (a (p ^ k) - 1)] := by
  sorry

/-- The conjecture holds for every product $n = pq$ of two distinct primes. -/
theorem conjecture.variants.prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ((p * q).Prime ∧ p * q ≠ 2) ↔ (p * q) ^ 2 ≡ 1 [MOD a (p * q) * (a (p * q) - 1)] := by
  sorry

end OeisA224
