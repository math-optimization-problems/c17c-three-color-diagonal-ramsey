module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Card
import ThreeColorDiagonalRamseyImpl.DiagonalH3


@[expose] public section

namespace ThreeColorDiagonalRamsey

theorem three_color_diagonal_ramsey :
    ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → ⌊(383 / 20 : ℝ) ^ k⌋₊ ≤ n →
      ∀ c : Fin n → Fin n → Fin 3, (∀ u v : Fin n, c u v = c v u) →
        ∃ col : Fin 3, ∃ S : Finset (Fin n), S.card = k ∧
          ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = col :=
  ThreeColorDiagonalRamseyImpl.three_color_diagonal_ramsey_383_20

end ThreeColorDiagonalRamsey
