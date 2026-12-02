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
public import OeisA224Ordowski.PrimePow
public import OeisA224Ordowski.Ordowski

/-!
# OEIS A000224: solved cases of Ordowski's conjecture

* `OeisA224Ordowski.Basic`: the number of squares modulo `n`, `SquaresMod.a`, counts the squares
  of `ZMod n` and is multiplicative.
* `OeisA224Ordowski.PrimePow`: closed forms at prime powers, `SquaresMod.a_prime`,
  `SquaresMod.a_prime_pow` and `SquaresMod.a_two_pow`.
* `OeisA224Ordowski.Ordowski`: Ordowski's conjecture for odd primes (forward implication), even
  numbers, prime powers and products of two distinct primes.
-/
