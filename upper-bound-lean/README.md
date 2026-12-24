# Three-Color Diagonal Ramsey Upper Bound `383 / 20` (`19.15`)

- **Author**: G. Du
- **Target Constant**: `C_{17c} := lim_{k -> infty} R(k, k, k) ^ (1 / k)` (`teorth/optimizationproblems` `constants/17c.md`)
- **Lean Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)

## Statement

`Challenge.lean` states the target theorem using only Lean 4 core and Mathlib primitives:

```lean
theorem ThreeColorDiagonalRamsey.three_color_diagonal_ramsey :
    ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → ⌊(383 / 20 : ℝ) ^ k⌋₊ ≤ n →
      ∀ c : Fin n → Fin n → Fin 3, (∀ u v : Fin n, c u v = c v u) →
        ∃ col : Fin 3, ∃ S : Finset (Fin n), S.card = k ∧
          ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = col
```

`Challenge.lean` contains one placeholder `sorry` for Comparator checking. `Solution.lean` and all imported modules under `ThreeColorDiagonalRamseyImpl/` contain zero `sorry` and use only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proof Architecture

The proof adapts the simultaneous common-neighborhood stacked-profile framework of T. Shanahan (`doi:10.5281/zenodo.25576159`). It certifies diagonal log-rate `H_3 = 2.9522` (closed via intermediate threshold `γ = 2.95225`, so `e^{H_3} ≈ 19.1480 < 383 / 20 = 19.15`, margin `ln 19.15 - H_3 ≈ 1.0 × 10^{-4}`). For comparison, Shanahan reports `H_3 = 2.9539` (`e^{H_3} ≈ 19.1806`, listed as `19.19` and marked `*` in `constants/17c.md`), and T. Tanaka ([`PALOMAR-2026-12-22-000125 v1`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000125&version=1)) formalized `118 / 5 = 23.6`.

1. **Elementary Inequalities & Kernel Arithmetic (`ThreeColorDiagonalRamseyImpl/Elementary.lean`)**:
   Exact arbitrary-precision integer (`Int`) Taylor lower/upper bounds for `Real.exp`, `Real.log`, and the relative-entropy divergence `divK p t`, together with convexity lemmas on `[0, 1]`.
2. **Two-Color & Three-Color Interval/Quadtree Certificates (`SchurTwo.lean`, `SchurTwoData.lean`, `SchurThreeCore.lean`, `SchurThreeShard0..7.lean`, `SchurThree.lean`)**:
   Four two-color profiles (`schur2Param1..4`) and 8 three-color Bernstein pieces (`schur3Q0..7`; 7 independent checks since `Q4 = Q3` by `rfl`), verified via quadtree subdivision (`checkSquare7`) and first-order plus tail coefficient bounds.
3. **One-Color & Multi-Color Weighted Walks (`OneWalk.lean`, `MultiWalk.lean`, `WalkBridge.lean`)**:
   Inductive weighted-walk lemmas (using finite Gram positive-definiteness kernels in `MultiWalk`/`WalkBridge`) turning pointwise common-neighborhood correlation bounds into logarithmic size bounds `log |W|` on graphs avoiding `K_k` in each color, lifted over compact parameter boxes via finite subcovers (`compact_mode2_lift`, `compact_mode3_lift`).
4. **Bootstrapped One-Color Profile (`BootProfile.lean`, `BootData.lean`)**:
   Self-bootstrapped one-color weighted-walk profile verified over exact integer intervals.
5. **36-Line Two-Color Off-Diagonal Stack (`StackH2.lean`, `StackH2Data0..3.lean`, `StackH2Cert.lean`)**:
   Inductive certification of 36 `h = 2` lines (`certifiedH2Lines_sound`) via contiguous strip-and-cell covers combining one-color (`mode = 1`), two-color (`mode = 2`), and three-color (`mode = 3`) corner bounds.
6. **12-Strip Three-Color Diagonal Closure (`DiagonalH3Data.lean`, `DiagonalH3.lean`, `Solution.lean`)**:
   Non-inductive 12-strip cover (`h3DiagStrips_cov`) of the sorted-degree simplex `0 <= p_2 <= p_1 <= p_0`, `p_0 + p_1 + p_2 = 1`, combined with 6-way `S_3` pigeonhole sorting (`diag_log_bound_2952200`) to prove `Real.log W.card <= (2952200 / 1000000) * k + C` and conclude `R(k, k, k) <= floor((383 / 20) ^ k)` for all sufficiently large `k` (`three_color_diagonal_ramsey_383_20`).

## Scope & Limitations

- The theorem establishes `limsup_{k -> infty} R(k, k, k) ^ (1 / k) <= 383 / 20 = 19.15`. The existence of the limit `C_{17c}` remains open.
- The starting threshold `K` is existential (not explicitly computed).
- Off-diagonal three-color Ramsey numbers and `r >= 4` colors are outside the scope of this package.
- This formalization is `unreviewed` (`formalization.yaml`).

## Verification

Measured cold build on 28 modules: `~794 s` wall time, `~2.83 GiB` peak single-module RSS (`MultiWalk`), projected `~6.18 GiB` on 16-vCPU runners.

```bash
lake exe cache get
lake build Challenge Solution
```

## AI Assistance

Prepared with AI assistance.

---

## License

MIT License. Copyright (c) 2026 G. Du. See `../LICENSE`.
