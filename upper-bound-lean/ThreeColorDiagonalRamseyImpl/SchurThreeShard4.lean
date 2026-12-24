module

public import ThreeColorDiagonalRamseyImpl.SchurThreeCore
import ThreeColorDiagonalRamseyImpl.SchurThreeShard3

namespace ThreeColorDiagonalRamseyImpl

private theorem schur3Q4_eq_Q3 : schur3Q4 = schur3Q3 := by rfl

public theorem schur3Q4_ok : checkSquare7 18 schur3Q4 0 0 1 = true := by
  rw [schur3Q4_eq_Q3]
  exact schur3Q3_ok

end ThreeColorDiagonalRamseyImpl
