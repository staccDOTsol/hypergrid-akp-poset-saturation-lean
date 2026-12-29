# Changelog

## 2026-12-29T16:39:14Z

- Summary: Initial release of `HypergridAkPSat.lean`, proving `(t - 1) * n + 1 <= sat*([t]^n, A_k * P)` and `(t - 1) * n + 1 <= sat*([t]^n, P * A_k)` for all `t >= 2`, `n >= 1`, `k >= 2`, and all finite posets `P` (including empty `P`), via `has_straddle_pair_AkP` and `grid_straddle_lb`, together with corollaries for `V_k`, `Lambda_k`, `K_{r, s}`, `A_k`, and complete multipartite posets with top or bottom layer `>= 2`, plus exact tightness `sat*([t]^n, A_2) = sat*([t]^n, V_2) = sat*([t]^n, Lambda_2) = (t - 1) * n + 1` via `canonChain` (and its reversal). Includes Line-1 GitHub Sponsors link and `.github/FUNDING.yml`.
- Changed files: `HypergridAkPSat.lean`, `README.md`, `LICENSE`, `CHANGELOG.md`, `.github/FUNDING.yml`, `SHA256SUMS.txt`.
- Metric delta: Upgrades `arXiv:2604.12641` Theorem 3 (`Omega(sqrt(n))` for UCTP posets in `[t]^n`) to explicit sharp linear `(t - 1) * n + 1` for all `A_k * P` and `P * A_k` (exact for `A_2`, `V_2`, and `Lambda_2` for all `t >= 2, n >= 1`), and strictly generalizes `AkPSat.lean` (`t = 2`).
- Verification status: Lean `4.37.1` (`-DautoImplicit=false`, zero imports, zero Mathlib, zero `set_option`, zero `sorry`, zero `native_decide`): `RC=0`, `0` errors, `0` warnings, `73` theorems total, `16/16` headline theorems strictly `[propext, Classical.choice, Quot.sound]`; independently audited and verified.
