module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Card

/-!
# Eventual Upper Bound `R(k, k, k) ≤ ⌊(383 / 20) ^ k⌋` for Three-Color Diagonal Ramsey Numbers

This challenge file states a single zero-custom-definition theorem for the classical three-color
diagonal Ramsey numbers `R(k, k, k)`:

> There exists `K : ℕ` such that for every `k ≥ K` and every `n ≥ ⌊(383 / 20 : ℝ) ^ k⌋₊`,
> every symmetric `3`-coloring `c : Fin n → Fin n → Fin 3` of the complete graph on `Fin n`
> contains a monochromatic `k`-clique `S : Finset (Fin n)` (a subset of cardinality `k` whose
> distinct pairs all receive the same color `col : Fin 3`).

## Scope and Definition Notes

- **Zero custom definitions**: `ThreeColorDiagonalRamsey.three_color_diagonal_ramsey` uses only
  Lean 4 core and Mathlib primitives (`ℕ`, `ℝ`, `Fin`, `Finset`, `Finset.card`, `Nat.floor`).
- **Edge-coloring convention**: `c : Fin n → Fin n → Fin 3` is required to be symmetric
  (`∀ u v, c u v = c v u`), and the clique predicate checks only off-diagonal pairs (`u ≠ v`), so
  diagonal values `c u u` are irrelevant.
- **Equivalent threshold form**: since `(383 / 20 : ℝ) ^ k ≥ 0`, the integer hypothesis
  `⌊(383 / 20 : ℝ) ^ k⌋₊ ≤ n` is equivalent to `(383 / 20 : ℝ) ^ k < (n : ℝ) + 1`.
- **Scope boundary**: the threshold `K` is existential (non-explicit); this repository does not
  provide an explicit `K`, lower bounds on `R(k, k, k)`, off-diagonal or `r ≥ 4` bounds, or the
  existence/value of `lim_{k → ∞} R(k, k, k) ^ (1 / k)`.
-/

@[expose] public section

namespace ThreeColorDiagonalRamsey

/-- Eventual exponential upper bound `R(k, k, k) ≤ ⌊(383 / 20) ^ k⌋` (`383 / 20 = 19.15`) for
three-color diagonal Ramsey numbers: there exists `K : ℕ` such that for all `k ≥ K` and all
`n ≥ ⌊(383 / 20 : ℝ) ^ k⌋₊`, every symmetric `3`-coloring of `K_n` contains a monochromatic
clique of order `k`. -/
theorem three_color_diagonal_ramsey :
    ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → ⌊(383 / 20 : ℝ) ^ k⌋₊ ≤ n →
      ∀ c : Fin n → Fin n → Fin 3, (∀ u v : Fin n, c u v = c v u) →
        ∃ col : Fin 3, ∃ S : Finset (Fin n), S.card = k ∧
          ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = col := by
  sorry

end ThreeColorDiagonalRamsey
