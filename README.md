> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Universal Sharp Linear Lower Bound `(t - 1)n + 1` for Induced Saturation of `A_k * P` and `P * A_k` in the Hypergrid `[t]^n` (Standalone Lean 4.37.1)

A standalone, zero-import, zero-Mathlib Lean `4.37.1` proof establishing the universal sharp linear lower bound `(t - 1) * n + 1` for induced poset saturation of every one-sided linear sum `A_k * P` and `P * A_k` in ALL hypergrids `[t]^n`, together with exact tightness for `A_2`, `V_2`, and `Lambda_2`:

```
(t - 1) * n + 1 <= sat*([t]^n, A_k * P)              for ALL t >= 2, n >= 1, k >= 2, ALL finite P (incl. empty)
(t - 1) * n + 1 <= sat*([t]^n, P * A_k)              for ALL t >= 2, n >= 1, k >= 2, ALL finite P (incl. empty)
(t - 1) * n + 1 <= sat*([t]^n, V_k), sat*([t]^n, Lambda_k)      for ALL t >= 2, n >= 1, k >= 2
(t - 1) * n + 1 <= sat*([t]^n, K_{r, s})             for ALL t >= 2, n >= 1, max(r, s) >= 2
(t - 1) * n + 1 <= sat*([t]^n, A_k)                  for ALL t >= 2, n >= 1, k >= 2
(t - 1) * n + 1 <= sat*([t]^n, K_{n_1, ..., n_r})    whenever top layer >= 2 or bottom layer >= 2
sat*([t]^n, A_2) = sat*([t]^n, V_2) = sat*([t]^n, Lambda_2) = (t - 1) * n + 1   EXACT for ALL t >= 2, n >= 1
```

Here `posetSum P Q` (`P * Q`) places `P` strictly above `Q` (matching `arXiv:2509.10294v1`). Because both `A_k * P` and `P * A_k` are proved, the main bound is invariant under either linear-sum convention. `A_k` is the antichain of size `k`, `V_k = A_k * K_1`, `Lambda_k = K_1 * A_k`, `K_{r, s} = A_r * A_s`, and `sat*([t]^n, Q)` is the minimum size of an induced-`Q`-saturated subset of `[t]^n`.

In fact, the proof establishes a stronger structural theorem (`HypergridAkPSat.has_straddle_pair_AkP`): every induced-`(A_k * P)`-saturated family `F` in `[t]^n` (`t >= 2`, `k >= 2`) contains the top element `(t - 1, ..., t - 1)` and, for every coordinate `i in Fin n` and every threshold `c in {1, ..., t - 1}`, a straddling pair `(X, Y)` in `F x F` with `X_i = c - 1`, `Y_i >= c`, and `X_j = Y_j` for all `j != i`.

## Context and Prior Art

| Result | Lower bound in `[t]^n` | Scope |
| --- | --- | --- |
| Ciceksiz, Falgas-Ravry, Lato, and Sharifzadeh (Apr 2026, `arXiv:2604.12641`, Theorem 3) | `Omega(sqrt(n))` | UCTP posets with `>= 2` elements |
| Ciceksiz, Falgas-Ravry, Lato, and Sharifzadeh (Apr 2026, `arXiv:2604.12641`, Proposition 4) | `(t - 1)n + 1` (via Dilworth) | Antichains `A_k` (upper bound `(k - 1)(t - 1)n - k + 3`) |
| Ciceksiz, Falgas-Ravry, Lato, and Sharifzadeh (Apr 2026, `arXiv:2604.12641`, Theorem 5) | Polynomial upper bound `(nt^2)^c` | All `P_1 * A_k * P_2` |
| **This repository (`HypergridAkPSat.lean`, Lean 4.37.1)** | **`(t - 1) * n + 1`** | **All `A_k * P` and `P * A_k` (all finite `P`, incl. empty), all `t >= 2`, `n >= 1`, `k >= 2`** |
| **Exact tightness (`HypergridAkPSat.lean`, Lean 4.37.1)** | **`(t - 1) * n + 1` (exact)** | **`A_2`, `V_2`, and `Lambda_2` for all `t >= 2`, `n >= 1`** |

This resolves the linearity conjecture (Conjecture 6 of `arXiv:2604.12641`) with explicit constant `t - 1` for every one-sided linear sum `A_k * P` and `P * A_k` (including `V_k`, `Lambda_k`, `K_{r, s}`, and complete multipartite posets with top or bottom layer `>= 2`), and upgrades `Omega(sqrt(n))` to exact `(t - 1)n + 1` for `V_2` and `Lambda_2`. For `A_k`, our theorem gives a direct Dilworth-free proof matching Proposition 4 of `arXiv:2604.12641`. At `t = 2`, this strictly generalizes [`staccDOTsol/akp-poset-saturation-lean`](https://github.com/staccDOTsol/akp-poset-saturation-lean) (`n + 1 <= sat*([2]^n, A_k * P)` and `sat*([2]^n, P * A_k)`).

**Open questions:**
- Exact values of `sat*([t]^n, A_k * P)` for `k >= 3` (for example `V_3` and `Lambda_3` in `[t]^n`, conjectured `2(t - 1)n`).
- Tight linear lower bounds for general `P_1 * A_k * P_2` in `[t]^n` when neither extreme layer is an antichain of size `>= 2`.

## Proof Overview

Fix `t >= 2`, `n >= 1`, `k >= 2`, a finite poset `P`, and an induced-`(A_k * P)`-saturated family `F` in `[t]^n`:

1. **Top element (`top_mem_AkP_sat`):** Since `k >= 2`, `(t - 1, ..., t - 1)` cannot appear in `A_k` (it dominates every other element) nor in `P` (it dominates `A_k`), so `top in F`.
2. **Straddling pair for every `(i, c)` (`has_straddle_pair_AkP`):** Fix `i in Fin n` and `c in {1, ..., t - 1}`, and let `drop Z := Z|_{i -> c - 1}`. Suppose no `(X, Y) in F x F` satisfies `X_i = c - 1`, `Y_i >= c`, and `X_j = Y_j` for all `j != i`. Define `Q(Z)` to hold iff `Z in F`, `Z_i >= c`, and there exists an induced copy `f` of `P` in `F` strictly below `drop Z`.
   - Since `drop top not in F`, saturation yields a copy `(g, f)` of `A_k * P` in `drop top :: F`. Every strict superset of `drop top` lies on a single chain varying only in coordinate `i`, so `drop top` cannot sit in `P` (since `k >= 2`). Hence `drop top` sits in `A_k`, establishing `Q(top)`.
   - Pick `Y in Q` of minimum coordinate sum `gSum Y` (with witness `f` strictly below `drop Y`). Saturation on `drop Y not in F` yields `(g', f')`. If `drop Y` sits in `P`, combining `f` with `g'` gives a copy in `F`, contradiction. If `drop Y` sits in `A_k` at `r_0`, replacing `g' r_0` with `Y` yields a copy in `F` unless some `g' r` (`r != r_0`) satisfies `g' r < Y`. Then `g' r_i >= c` (else `g' r <= drop Y`), and every `f' b` satisfies `f' b < drop (g' r)` (equality would produce the forbidden straddling pair `(f' b, g' r)`), giving `Q(g' r)` with `gSum (g' r) < gSum Y`, contradiction.
3. **Slice-partition lower bound (`grid_straddle_lb`):** Induct on the size of a duplicate-free list `L` of `(i, c)` constraints (`1 <= c < t`). Pick a coordinate `i` appearing in `L` with `d >= 1` thresholds; the witnesses `X` occupy `d` distinct slices `F_{c - 1}`, and `Y` for the largest threshold occupies a slice `F_{v*}` with `v* >= c_max`, giving at least `d + 1` nonempty slices. Every constraint on `j != i` stays inside a single slice `F_v`. Summing the inductive hypothesis over nonempty slices gives `|L| + 1 <= |F|`. Applying this to all `(t - 1) * n` pairs `(i, c)` gives `(t - 1) * n + 1 <= |F|`.
4. **Order duality (`sat_grid_PAk_ge`):** Reversing coordinates via `gRev` (`z -> t - 1 - z`) converts `P * A_k` to `A_k * P^op` with the same family size.
5. **Exact tightness (`canonChain_A2_sat`, `canonChain_V2_sat`, `canonChain_Lambda2_sat`):** The canonical maximal chain of length `(t - 1) * n + 1` stepping one coordinate at a time from `0` to `t - 1` is totally ordered (hence `A_2`-free and `V_2`-free), and adding any `Z` outside it yields `u < Z`, `u < v`, and `Z || v` (taking `u` maximal in the chain below `Z` and `v` its successor), proving saturation for both `A_2` and `V_2`, and by `gRev` for `Lambda_2`.

## Main Theorems (`HypergridAkPSat.lean`)

| Theorem | Role | Axioms |
| --- | --- | --- |
| `HypergridAkPSat.grid_straddle_lb` | Slice-partition induction: `L.length + 1 <= F.length` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.top_mem_AkP_sat` | `top in F` for all `t >= 1`, `k >= 2`, all finite `P` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.has_straddle_pair_AkP` | Straddling pair `(X, Y)` for every `(i, c)` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.sat_grid_AkP_ge` | `(t - 1) * n + 1 <= F.length` for `A_k * P` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.sat_grid_PAk_ge` | `(t - 1) * n + 1 <= F.length` for `P * A_k` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.sat_grid_Vk_ge` | `(t - 1) * n + 1 <= F.length` for `V_k = A_k * K_1` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.sat_grid_Lambda_k_ge` | `(t - 1) * n + 1 <= F.length` for `Lambda_k = K_1 * A_k` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.sat_grid_Krs_ge` | `(t - 1) * n + 1 <= F.length` for `K_{r, s}` (`max(r, s) >= 2`) | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.sat_grid_Ak_ge` | `(t - 1) * n + 1 <= F.length` for `A_k` (`k >= 2`) | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.sat_grid_multiPoset_top_ge` | Complete multipartite posets with top layer `>= 2` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.sat_grid_multiPoset_bot_ge` | Complete multipartite posets with bottom layer `>= 2` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.canonChain_length` | `(canonChain t n ht).length = (t - 1) * n + 1` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.canonChain_A2_sat` | Exact `A_2`-saturated family of size `(t - 1) * n + 1` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.canonChain_V2_sat` | Exact `V_2`-saturated family of size `(t - 1) * n + 1` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.canonChain_Lambda2_sat` | Exact `Lambda_2`-saturated family of size `(t - 1) * n + 1` | `[propext, Classical.choice, Quot.sound]` |
| `HypergridAkPSat.canonChain_rev_length` | `((canonChain t n ht).map gRev).length = (t - 1) * n + 1` | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false HypergridAkPSat.lean
```

- Zero imports, zero Mathlib, zero `Std`, zero `set_option`, zero `sorry`, zero `native_decide`, zero `axiom`/`unsafe`/`partial`.
- Exits `0` with `0` errors and `0` warnings; `73` theorems total, `16/16` headline theorems strictly `[propext, Classical.choice, Quot.sound]`.
- `HypergridAkPSat.lean`: `1,485` lines, `75,256` bytes, SHA-256 `4450a71836e508fb0e4389d0251fa069569004ec42985f60afad1dc48bfbc223`.

## Author and License

Author: Jarett Dunn (`@staccoverflow`)
License: MIT (see `LICENSE`)
