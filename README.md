# OEIS A000224 in Lean 4: solved cases of Ordowski's conjecture on the number of squares mod n

A complete Lean 4 / Mathlib formalization, with no `sorry` and only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`, of closed forms for the number of squares modulo
`n` ([OEIS A000224](https://oeis.org/A000224)) and of four solved cases of **Ordowski's
conjecture**: for `n > 1`, `n² ≡ 1 (mod a(n)(a(n) − 1))` if and only if `n` is an odd prime. It is
prepared for the [Palomar Registry](https://palomar-registry.org/).

## Statement

`a(n)` is the number of squares modulo `n` (with `a(0) = 1`, as upstream):

```lean
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))
```

| Lean declaration (in `Challenge.lean`) | Statement |
| --- | --- |
| `OeisA224.a_prime` | `p.Prime → p ≠ 2 → a p = (p + 1) / 2` |
| `OeisA224.a_prime_pow` | `p.Prime → p ≠ 2 → a (p ^ k) = p ^ (k + 1) / (2 * p + 2) + 1` |
| `OeisA224.a_two_pow` | `k ≠ 0 → a (2 ^ k) = 2 ^ k / 6 + 2` |
| `OeisA224.conjecture.variants.odd_prime` | `p.Prime → p ≠ 2 → p ^ 2 ≡ 1 [MOD a p * (a p - 1)]` |
| `OeisA224.conjecture.variants.even` | `Even n → ((n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)])` |
| `OeisA224.conjecture.variants.prime_pow` | the same equivalence for `n = p ^ k`, `p` prime, `1 ≤ k` |
| `OeisA224.conjecture.variants.prime_mul_prime` | the same equivalence for `n = p * q`, `p ≠ q` primes |

The definition is copied verbatim from `FormalConjectures/OEIS/224.lean` of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(main, commit `77fb06af`), where the conjecture itself is `OeisA224.conjecture`
(`research open`). The seven theorems, with their docstrings, are copied verbatim from the
version of that file on branch `oeis-224` of `liuhua3251/formal-conjectures` (commit
`7b1b2539`), which records them with `sorry` alongside issue #8766. The closed forms
are those stated by David W. Wilson on the OEIS page; Ordowski's conjecture is the OEIS comment of
Apr 13 2025.

## Proof outline

**1. Counting squares** (`OeisA224Ordowski/Basic.lean`). For `n ≠ 0`, `a n` is the number of
squares in `ZMod n` (`SquaresMod.a_eq_card_image_sq`), and `a` is multiplicative by the Chinese
remainder theorem (`SquaresMod.a_mul`, via `ZMod.chineseRemainder`).

**2. Prime powers** (`OeisA224Ordowski/PrimePow.lean`). The squares modulo `p^m` split into

* those prime to `p`: the image of squaring on the unit group, counted with
  `|ker| · |image| = φ(p^m)`. The kernel consists of the square roots of `1`, which are `±1` for
  odd `p` and `±1, ±(1 + 2^(m−1))` modulo `2^m`, for `m ≥ 3`;
* those divisible by `p`: exactly `p²` times the squares modulo `p^(m−2)`, for `m ≥ 2`.

Smaller exponents (`m < 2` in the reduction, `m < 3` for the four roots) are handled separately
in the Lean proof.

This gives `2a(p) = p + 1`, the recursion `2a(p^(k+2)) = 2a(p^k) + p^(k+1)(p − 1)` and, by
two-step induction, `2(p + 1)a(p^k) = p^(k+1) + (p + 2 or 2p + 1)` according to the parity of `k`,
hence `a_prime_pow`; similarly `a(2^(m+3)) = a(2^(m+1)) + 2^m` gives `a_two_pow`.

**3. Ordowski's conjecture** (`OeisA224Ordowski/Ordowski.lean`).

* *Odd primes*: `a(p)(a(p) − 1) = (p² − 1)/4` divides `p² − 1`.
* *Even `n`*: `n²` is even and so is `a(n)(a(n) − 1)`, so the congruence fails, and `n` is not
  an odd prime.
* *Prime powers `p^k`, odd `p`, `k ≥ 2`*: for even `k`, `p` divides `a(p^k) − 1`, which divides
  `p^(2k) − 1`, impossible since `p ∣ p^(2k)`; for odd `k`, `B = a(p^k) − 1` divides `p^(k+1) − 1` (closed form) and
  `p^(2k) − 1`, hence `p² − 1`, but `B > p² − 1` once `k ≥ 3`. The Lean proof splits this case
  into separate branches: the even case is used for `p = 2`, and the odd-prime result covers
  `k = 1` with `p` odd.
* *Products `pq`* of odd primes `p = 2u − 1 < q = 2v − 1`, where `a(pq) = uv`: modulo
  `uv(uv − 1)`, `(pq)² − 1 ≡ R = 24uv − 16uv(u + v) + 4(u + v)² − 4(u + v)`. If
  `16(u + v) ≤ uv + 22`, then `0 < −R < uv(uv − 1)`, which is impossible. Otherwise `u < 32`, and
  reducing modulo `v` gives `v ∣ 4u(u − 1)`. Writing `4u(u − 1) = vw`, the cofactor satisfies
  `w < 4(u − 1)`, so the remaining cases are the 1860 pairs `(u, w)` with `2 ≤ u < 32`,
  `w < 4(u − 1)`, which `decide +kernel` checks (`SquaresMod.not_modEq_of_lt_32`).

## Kernel computation

Palomar allows only `propext`, `Classical.choice` and `Quot.sound`, so the finite check is a kernel
computation (no `native_decide`), replayed by the Lean kernel and the external kernels NanoDa and
con-ron. Before settling on the search, both versions were timed in a standalone Palomar project
that proves only the search (Apple Silicon Mac, 8 GB, Lean v4.36.0; each `lake comparator` time
includes about 12 s of export and loading):

| Search | Pairs | Elaboration | `lake comparator`: Lean | + NanoDa | + con-ron |
| --- | ---: | ---: | ---: | ---: | ---: |
| all `u < 32`, `v < 961` (first version) | 30,752 | 2.5 s | 14.1 s | 14.2 s | 25.7 s |
| cofactors `w < 4(u − 1)` (this repository) | 1,860 | 0.9 s | 12.4 s | 12.9 s | 17.6 s |

For the whole `Solution`, one `lake comparator` run takes 45–50 s whichever external kernel is
added (peak memory about 1.5 GB); con-ron adds about 12 s of CPU time and NanoDa about 2 s.

## Layout

| File | Lines | Content |
| --- | ---: | --- |
| `Challenge.lean` | 92 | the statement of record (audit this file) |
| `Solution.lean` | 85 | the same declarations, proved from the library |
| `OeisA224Ordowski/Basic.lean` | 90 | `SquaresMod.a`, squares in `ZMod n`, multiplicativity |
| `OeisA224Ordowski/PrimePow.lean` | 336 | square roots of `1`, counting, closed forms |
| `OeisA224Ordowski/Ordowski.lean` | 199 | the four cases of Ordowski's conjecture |
| `comparator.json` | | the declarations and axioms that Comparator checks |
| `formalization.yaml` | | Palomar metadata (sources, scope, automation, review) |

## Verification

All checks were run locally on Lean / Mathlib `v4.36.0`:

- `palomar-kit check --full --no-sandbox` passes 11/11. This covers the static checks, a serial
  `lake build --wfail` of all 6 modules, `pp.all` identity of the definition and the seven theorem
  types between `Challenge` and `Solution`, an axiom audit (only `propext`, `Classical.choice` and
  `Quot.sound`), and `lake comparator`, accepted by the Lean, NanoDa and con-ron kernels. CI runs
  the comparator in a bubblewrap sandbox.
- **`type_of%` transfer to formal-conjectures.** The library was recompiled inside
  formal-conjectures (Lean / Mathlib `v4.33.1`, with no warnings) against the seven `sorry`
  declarations of branch `oeis-224` (commit `7b1b2539`). All seven transfers hold with
  `[propext, Classical.choice, Quot.sound]`:

  ```lean
  theorem transfer_1 : type_of% @OeisA224.a_prime := @SquaresMod.a_prime
  theorem transfer_2 : type_of% @OeisA224.a_prime_pow := @SquaresMod.a_prime_pow
  theorem transfer_3 : type_of% @OeisA224.a_two_pow := @SquaresMod.a_two_pow
  theorem transfer_4 : type_of% @OeisA224.conjecture.variants.odd_prime :=
    @SquaresMod.ordowski_odd_prime
  theorem transfer_5 : type_of% @OeisA224.conjecture.variants.even := @SquaresMod.ordowski_even
  theorem transfer_6 : type_of% @OeisA224.conjecture.variants.prime_pow :=
    @SquaresMod.ordowski_prime_pow
  theorem transfer_7 : type_of% @OeisA224.conjecture.variants.prime_mul_prime :=
    @SquaresMod.ordowski_prime_mul_prime
  ```

  The library avoids names that changed between the two versions (for example `if_pos`/`if_neg`,
  deprecated in v4.36, are replaced by `simp only [h, ↓reduceIte]`).

## Check locally

```bash
palomar-kit check --full
```

Or, with Lake only (one Lean process at a time on small machines):

```bash
lake build --wfail
```

## Submit

Push, wait for the `CI` and `Palomar preflight` workflows to pass, then submit at
<https://submit.palomar-registry.org/>.

## Prior work

The Palomar Registry has no entry for A000224. A prior-work search (Palomar Registry,
formal-conjectures pull requests and issues, aggregators and GitHub code search) found:

- [formal-conjectures issue #8766](https://github.com/google-deepmind/formal-conjectures/issues/8766)
  (by the maintainer of this repository) records the elementary proofs that this formalization
  follows, with the differences noted in `formalization.yaml`.
- [formal-conjectures pull request #8773](https://github.com/google-deepmind/formal-conjectures/pull/8773)
  (open) proves in Lean the odd-prime and even cases and multiplicativity, and states the case of
  at most two distinct prime factors, which contains the prime-power and two-prime cases, with
  `sorry` and a link to an informal proof and an exact-arithmetic verifier.
- The [open-math-agents](https://github.com/lefttosolve2/open-math-agents) aggregator has
  sorry-free Lean proofs, in a reduction tree for `OeisA224.conjecture`, of the odd-prime, even,
  prime-power and two-prime-factor cases (including `p^e q^f`). They are not registered on Palomar.

Neither was used. See `related_formalizations` in `formalization.yaml`.

## AI assistance

This formalization was written with Claude Code (model `claude-opus-5-5`) acting as a coding agent
under the direction of the maintainer. The workflow is described in `formalization.yaml`
(`automation`).

## Licence

Apache-2.0. `Challenge.lean` and `Solution.lean` contain a definition and statements from
google-deepmind/formal-conjectures (Apache-2.0).

## 中文简介

本仓库在 Lean 4 / Mathlib（v4.36.0）中完整证明了关于“模 n 平方剩余个数” a(n)（OEIS A000224）的七条命题，不含 `sorry`，只用三条标准公理：

- 三条闭式公式：奇素数 p 有 a(p) = (p+1)/2、a(p^k) = ⌊p^(k+1)/(2p+2)⌋ + 1；k ≥ 1 时 a(2^k) = ⌊2^k/6⌋ + 2（OEIS 上 David W. Wilson 给出的公式）。
- Ordowski 猜想（n > 1 时，n² ≡ 1 (mod a(n)(a(n)−1)) 当且仅当 n 是奇素数）的四个已解决情形：奇素数的正向蕴含，以及 n 为偶数、素数幂、两个不同素数之积时的等价。

定义 `a` 逐字取自 formal-conjectures 上游 `OEIS/224.lean`，七条命题（连同文档注释）逐字取自 `oeis-224` 分支上以 `sorry` 记录的版本。猜想本身仍是 `research open`：至少三个不同素因子、以及 p^e q^f（e+f ≥ 3）的情形本仓库没有覆盖。

证明思路：

1. **计数与乘性**（`Basic.lean`）：a(n) 等于 `ZMod n` 中平方元的个数；由中国剩余定理得乘性。
2. **素数幂**（`PrimePow.lean`）：模 p^m 的平方分成与 p 互素的部分（单位群上平方映射的像，用“核 × 像 = φ(p^m)”计数，核是 1 的平方根：奇素数时为 ±1；p = 2 且 m ≥ 3 时为 ±1、±(1+2^(m−1))）和被 p 整除的部分（m ≥ 2 时恰为模 p^(m−2) 的平方乘以 p²），由此递推得到闭式公式；更小的指数在 Lean 证明中单独处理。
3. **Ordowski 猜想**（`Ordowski.lean`）：奇素数时 a(p)(a(p)−1) = (p²−1)/4；偶数时两边都不成立；对奇素数 p 且 k ≥ 2 的素数幂，k 为偶数时 p 整除 a(p^k)−1，k 为奇数时 a(p^k)−1 同时整除 p^(k+1)−1 和 p^(2k)−1，从而整除 p²−1，但它比 p²−1 大；Lean 证明对此分设分支：p = 2 用偶数情形，p 为奇数且 k = 1 用奇素数结果；pq 情形先用大小估计排除 16(u+v) ≤ uv+22，剩下 u < 32 且 v ∣ 4u(u−1)，按余因子 w = 4u(u−1)/v < 4(u−1) 枚举，共 1860 对，由 `decide +kernel` 在内核中检验。

**三内核耗时**：最初的写法是对 u < 32、v < 961 共 30752 对暴力检验。单独测试时，con-ron 下的 comparator 用了 25.7 秒，还在可接受范围，但改成按余因子枚举后只剩 1860 对，三个内核都更快（Lean 12.4 秒、加 NanoDa 12.9 秒、加 con-ron 17.6 秒，其中约 12 秒是导出开销），证明也省掉了两段上界推导。完整 Solution 的一次 comparator 约 45–50 秒，峰值内存约 1.5 GB。

本地 `palomar-kit check --full --no-sandbox` 11/11 全部通过；在 formal-conjectures（v4.33.1）里做的 `type_of%` 跨版本验证七条全部通过。

**已有工作**：Palomar 注册表里没有 A000224 的条目。formal-conjectures 的 PR #8773（未合并）在仓库内证了奇素数、偶数情形和乘性，并以 `sorry` 加非形式证明链接的方式陈述了“至多两个不同素因子”的情形；open-math-agents 聚合库里有覆盖奇素数、偶数、素数幂和两素因子情形的无 `sorry` Lean 证明（未注册 Palomar）。两者都没有使用，详见 `formalization.yaml` 的 `related_formalizations`。
