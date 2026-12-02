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

public import OeisA224Ordowski

@[expose] public section

/-!
# OEIS A000224: solved cases of Ordowski's conjecture (solution)

This module restates the definition of `Challenge.lean` verbatim and proves the seven advertised
theorems from the library `OeisA224Ordowski`, whose definition `SquaresMod.a` has the same body;
the bridge is by unfolding definitions.

* `OeisA224Ordowski/Basic.lean`: `SquaresMod.a n` counts the squares of `ZMod n`, and `SquaresMod.a`
  is multiplicative (Chinese remainder theorem).
* `OeisA224Ordowski/PrimePow.lean`: the closed forms at prime powers, by counting the squares
  modulo $p^m$ prime to $p$ through the kernel of squaring on the unit group.
* `OeisA224Ordowski/Ordowski.lean`: the four cases of Ordowski's conjecture. For $n = pq$ with
  $p = 2u - 1 < q = 2v - 1$, a size argument leaves $u < 32$ and $v \mid 4u(u-1)$; writing
  $4u(u-1) = vw$ with $w < 4(u-1)$, the 1860 pairs $(u, w)$ are checked by `decide +kernel`.
-/

namespace OeisA224

/-- The number of squares modulo $n$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

/-- For an odd prime $p$, $a(p) = (p + 1) / 2$: the squares modulo $p$ are $0$ and the
$(p - 1) / 2$ quadratic residues. -/
theorem a_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : a p = (p + 1) / 2 :=
  SquaresMod.a_prime hp hp2

/-- For an odd prime $p$ and every $k$, $a(p^k) = \lfloor p^{k+1} / (2p + 2) \rfloor + 1$
(David W. Wilson, OEIS A000224). -/
theorem a_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    a (p ^ k) = p ^ (k + 1) / (2 * p + 2) + 1 :=
  SquaresMod.a_prime_pow hp hp2 k

/-- For $k \ge 1$, $a(2^k) = \lfloor 2^k / 6 \rfloor + 2$ (David W. Wilson, OEIS A000224). -/
theorem a_two_pow {k : ℕ} (hk : k ≠ 0) : a (2 ^ k) = 2 ^ k / 6 + 2 :=
  SquaresMod.a_two_pow hk

/-- If $p$ is an odd prime, then $p^2 \equiv 1 \pmod{a(p)(a(p)-1)}$, since
$a(p)(a(p)-1) = (p^2 - 1) / 4$. This is the forward implication of the conjecture. -/
theorem conjecture.variants.odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ^ 2 ≡ 1 [MOD a p * (a p - 1)] :=
  SquaresMod.ordowski_odd_prime hp hp2

/-- The conjecture holds for every even $n$: both sides are false, since $n^2$ and
$a(n)(a(n)-1)$ are even. -/
theorem conjecture.variants.even {n : ℕ} (hn : Even n) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] :=
  SquaresMod.ordowski_even hn

/-- The conjecture holds for every prime power $n = p^k$ with $k \ge 1$. -/
theorem conjecture.variants.prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p ^ k).Prime ∧ p ^ k ≠ 2) ↔ (p ^ k) ^ 2 ≡ 1 [MOD a (p ^ k) * (a (p ^ k) - 1)] :=
  SquaresMod.ordowski_prime_pow hp hk

/-- The conjecture holds for every product $n = pq$ of two distinct primes. -/
theorem conjecture.variants.prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ((p * q).Prime ∧ p * q ≠ 2) ↔ (p * q) ^ 2 ≡ 1 [MOD a (p * q) * (a (p * q) - 1)] :=
  SquaresMod.ordowski_prime_mul_prime hp hq hpq

end OeisA224
