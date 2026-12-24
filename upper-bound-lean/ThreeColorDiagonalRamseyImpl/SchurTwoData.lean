module

public import ThreeColorDiagonalRamseyImpl.SchurTwo
import Mathlib.Tactic.Linarith
import ThreeColorDiagonalRamseyImpl.SchurThreeShard6


namespace ThreeColorDiagonalRamseyImpl

private lemma checkStripChunk2_append (P : Schur2Params) (cN cD mN mD eN eD : ℤ)
    (hmD : 0 < mD) (xs ys : List Strip2)
    (hx : checkStripChunk2 P cN cD mN mD xs = true)
    (hy : checkStripChunk2 P mN mD eN eD ys = true) :
    checkStripChunk2 P cN cD eN eD (xs ++ ys) = true := by
  induction xs generalizing cN cD with
  | nil =>
    simp only [checkStripChunk2, decide_eq_true_eq] at hx
    cases ys with
    | nil =>
      simp only [List.nil_append, checkStripChunk2, decide_eq_true_eq] at hy ⊢
      have h1 : cN * eD * mD = eN * cD * mD := by
        rw [mul_right_comm cN eD mD, hx, mul_right_comm mN cD eD, hy, mul_right_comm eN mD cD]
      exact mul_right_cancel₀ (ne_of_gt hmD) h1
    | cons st rest =>
      simp only [List.nil_append, checkStripChunk2, Bool.and_eq_true, decide_eq_true_eq] at hy ⊢
      refine ⟨⟨?_, hy.1.2⟩, hy.2⟩
      have h1 : st.lN * cD * mD = cN * st.dLR * mD := by
        rw [mul_right_comm st.lN cD mD, hy.1.1, mul_right_comm mN st.dLR cD, ← hx, mul_right_comm cN mD st.dLR]
      exact mul_right_cancel₀ (ne_of_gt hmD) h1
  | cons st rest ih =>
    simp only [List.cons_append, checkStripChunk2, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, ih st.rN st.dLR hx.2⟩

@[expose] public def schur2Param1 : Schur2Params where
  thN := 321; thD := 1000
  tN := 533; tD := 1000
  hN := 227; hD := 250
  pStarN := 1; pStarD := 4
  JStarN := 17; JStarD := 5
  a0N := 1; a0D := 3
  beta0N := 1; beta0D := 100000000
  M := 100000000
  AN := 50706100; BN := 56545200; bN := 15679500
  CnetN := 85028000; CcertN := 85029000
  Slo := -100; Shi := 128

@[expose] public def schur2Strips1_0 : List Strip2 := [
  ⟨false, -100, -43, 1, 0, 1⟩,
  ⟨false, -86, -29, 2, 0, 1⟩,
  ⟨false, -116, -59, 8, 0, 1⟩,
  ⟨true, -118, -61, 16, -929761, 250000⟩,
  ⟨true, -244, -187, 64, -2294343, 1000000⟩,
  ⟨true, -374, -317, 128, -1878503, 1000000⟩,
  ⟨true, -634, -577, 256, -167353, 100000⟩,
  ⟨true, -577, -520, 256, -1538133, 1000000⟩,
  ⟨true, -520, -463, 256, -701911, 500000⟩,
  ⟨true, -926, -869, 512, -1303847, 1000000⟩,
  ⟨true, -869, -812, 512, -154697, 125000⟩,
  ⟨true, -812, -755, 512, -585809, 500000⟩,
  ⟨true, -755, -698, 512, -1105983, 1000000⟩,
  ⟨true, -698, -641, 512, -26017, 25000⟩,
  ⟨true, -641, -584, 512, -975719, 1000000⟩,
  ⟨true, -584, -527, 512, -227777, 250000⟩,
  ⟨true, -527, -470, 512, -846857, 1000000⟩,
  ⟨true, -470, -413, 512, -31319, 40000⟩,
  ⟨true, -413, -356, 512, -719469, 1000000⟩,
  ⟨true, -356, -299, 512, -656349, 1000000⟩,
  ⟨true, -299, -242, 512, -593623, 1000000⟩,
  ⟨true, -242, -185, 512, -265649, 500000⟩,
  ⟨true, -185, -128, 512, -234691, 500000⟩,
  ⟨true, -128, -71, 512, -407883, 1000000⟩,
  ⟨true, -71, -14, 512, -173403, 500000⟩,
  ⟨true, -14, 43, 512, -3577, 12500⟩,
  ⟨true, 43, 100, 512, -225949, 1000000⟩,
  ⟨true, 100, 157, 512, -8309, 50000⟩,
  ⟨true, 314, 371, 1024, -121647, 1000000⟩,
  ⟨true, 371, 428, 1024, -92099, 1000000⟩,
  ⟨true, 428, 485, 1024, -7833, 125000⟩,
  ⟨true, 485, 542, 1024, -33343, 1000000⟩
]

@[expose] public def schur2Strips1_1 : List Strip2 := [
  ⟨true, 542, 599, 1024, -517, 125000⟩,
  ⟨true, 599, 656, 1024, 6239, 250000⟩,
  ⟨true, 656, 713, 1024, 13483, 250000⟩,
  ⟨true, 713, 770, 1024, 10349, 125000⟩,
  ⟨true, 385, 442, 512, 25173, 200000⟩,
  ⟨true, 442, 499, 512, 91443, 500000⟩,
  ⟨true, 499, 556, 512, 119719, 500000⟩,
  ⟨true, 556, 613, 512, 295517, 1000000⟩,
  ⟨true, 613, 670, 512, 351123, 1000000⟩,
  ⟨true, 335, 392, 256, 433641, 1000000⟩,
  ⟨true, 784, 841, 512, 515087, 1000000⟩,
  ⟨true, 841, 898, 512, 56879, 100000⟩,
  ⟨true, 1796, 1853, 1024, 121751, 200000⟩,
  ⟨true, 1853, 1910, 1024, 2541, 4000⟩,
  ⟨true, 1910, 1967, 1024, 330813, 500000⟩,
  ⟨true, 1967, 2024, 1024, 171971, 250000⟩,
  ⟨true, 2024, 2081, 1024, 714023, 1000000⟩,
  ⟨true, 2081, 2138, 1024, 148009, 200000⟩,
  ⟨true, 1069, 1126, 512, 778857, 1000000⟩,
  ⟨true, 1126, 1183, 512, 166039, 200000⟩,
  ⟨true, 1183, 1240, 512, 176213, 200000⟩,
  ⟨true, 620, 677, 256, 478251, 500000⟩,
  ⟨true, 677, 734, 256, 1055477, 1000000⟩,
  ⟨true, 367, 424, 128, 240111, 200000⟩,
  ⟨true, 212, 269, 64, 739483, 500000⟩,
  ⟨true, 269, 326, 64, 456859, 250000⟩,
  ⟨true, 326, 383, 64, 2152513, 1000000⟩,
  ⟨true, 383, 440, 64, 307129, 125000⟩,
  ⟨true, 220, 277, 32, 2880943, 1000000⟩,
  ⟨true, 277, 334, 32, 53066, 15625⟩,
  ⟨true, 334, 391, 32, 386683, 100000⟩,
  ⟨true, 391, 448, 32, 1075659, 250000⟩
]

@[expose] public def schur2Strips1_2 : List Strip2 := [
  ⟨true, 448, 505, 32, 4710703, 1000000⟩,
  ⟨true, 505, 562, 32, 1019229, 200000⟩,
  ⟨true, 281, 338, 16, 5639901, 1000000⟩,
  ⟨true, 338, 395, 16, 631399, 100000⟩,
  ⟨true, 395, 452, 16, 347123, 50000⟩,
  ⟨true, 452, 509, 16, 3767231, 500000⟩,
  ⟨true, 509, 566, 16, 4048129, 500000⟩,
  ⟨true, 566, 623, 16, 4316171, 500000⟩,
  ⟨true, 623, 680, 16, 4573037, 500000⟩,
  ⟨true, 680, 737, 16, 192801, 20000⟩,
  ⟨true, 737, 794, 16, 5058167, 500000⟩,
  ⟨true, 794, 851, 16, 10576601, 1000000⟩,
  ⟨true, 851, 908, 16, 2204449, 200000⟩,
  ⟨true, 908, 965, 16, 2863609, 250000⟩,
  ⟨true, 965, 1022, 16, 11874181, 1000000⟩,
  ⟨true, 1022, 1079, 16, 12282347, 1000000⟩,
  ⟨true, 1079, 1136, 16, 792481, 62500⟩,
  ⟨true, 1136, 1193, 16, 130669, 10000⟩,
  ⟨true, 1193, 1250, 16, 13444559, 1000000⟩,
  ⟨true, 1250, 1307, 16, 13813209, 1000000⟩,
  ⟨true, 1307, 1364, 16, 2834667, 200000⟩,
  ⟨true, 1364, 1421, 16, 14525377, 1000000⟩,
  ⟨true, 1421, 1478, 16, 14869737, 1000000⟩,
  ⟨true, 1478, 1535, 16, 15206783, 1000000⟩,
  ⟨true, 1535, 1592, 16, 3884213, 250000⟩,
  ⟨true, 1592, 1649, 16, 15860257, 1000000⟩,
  ⟨true, 1649, 1706, 16, 8088643, 500000⟩,
  ⟨true, 1706, 1763, 16, 16488209, 1000000⟩,
  ⟨true, 1763, 1820, 16, 671731, 40000⟩,
  ⟨true, 1820, 1877, 16, 17092717, 1000000⟩,
  ⟨true, 1877, 1934, 16, 8693377, 500000⟩,
  ⟨true, 1934, 1991, 16, 1767559, 100000⟩
]

@[expose] public def schur2Strips1_3 : List Strip2 := [
  ⟨true, 1991, 2048, 16, 8979709, 500000⟩
]

public theorem schur2Header1_ok : checkHeader2 schur2Param1 = true := by
  decide +kernel

public theorem schur2Chunk1_0_ok :
    checkStripChunk2 schur2Param1 (-100) (1) (271) (512) schur2Strips1_0 = true := by
  decide +kernel

public theorem schur2Chunk1_1_ok :
    checkStripChunk2 schur2Param1 (271) (512) (14) (1) schur2Strips1_1 = true := by
  decide +kernel

public theorem schur2Chunk1_2_ok :
    checkStripChunk2 schur2Param1 (14) (1) (1991) (16) schur2Strips1_2 = true := by
  decide +kernel

public theorem schur2Chunk1_3_ok :
    checkStripChunk2 schur2Param1 (1991) (16) (128) (1) schur2Strips1_3 = true := by
  decide +kernel

@[expose] public def schur2Strips1 : List Strip2 :=
  schur2Strips1_0 ++ schur2Strips1_1 ++ schur2Strips1_2 ++ schur2Strips1_3

public theorem schur2Strips1_ok :
    checkStripChunk2 schur2Param1 (-100) 1 (128) 1 schur2Strips1 = true := by
  unfold schur2Strips1
  exact checkStripChunk2_append schur2Param1 (-100) 1 (1991) (16) (128) (1) (by decide) _ _ (checkStripChunk2_append schur2Param1 (-100) 1 (14) (1) (1991) (16) (by decide) _ _ (checkStripChunk2_append schur2Param1 (-100) 1 (271) (512) (14) (1) (by decide) _ _ (schur2Chunk1_0_ok) schur2Chunk1_1_ok) schur2Chunk1_2_ok) schur2Chunk1_3_ok

public theorem schur2Strips1_ne : schur2Strips1 ≠ [] := by
  simp [schur2Strips1, schur2Strips1_0]

@[expose] public def schur2Param2 : Schur2Params where
  thN := 1; thD := 5
  tN := 39; tD := 100
  hN := 153; hD := 200
  pStarN := 1; pStarD := 4
  JStarN := 17; JStarD := 5
  a0N := 1; a0D := 3
  beta0N := 1; beta0D := 100000000
  M := 100000000
  AN := 32882800; BN := 25919600; bN := 9529800
  CnetN := 69247000; CcertN := 69248000
  Slo := -100; Shi := 128

@[expose] public def schur2Strips2_0 : List Strip2 := [
  ⟨false, -100, -43, 1, 0, 1⟩,
  ⟨false, -86, -29, 2, 0, 1⟩,
  ⟨false, -116, -59, 8, 0, 1⟩,
  ⟨true, -472, -415, 64, -4194357, 1000000⟩,
  ⟨true, -415, -358, 64, -919857, 250000⟩,
  ⟨true, -716, -659, 128, -3299317, 1000000⟩,
  ⟨true, -659, -602, 128, -609931, 200000⟩,
  ⟨true, -602, -545, 128, -2803597, 1000000⟩,
  ⟨true, -545, -488, 128, -640427, 250000⟩,
  ⟨true, -488, -431, 128, -72643, 31250⟩,
  ⟨true, -431, -374, 128, -523197, 250000⟩,
  ⟨true, -374, -317, 128, -933453, 500000⟩,
  ⟨true, -317, -260, 128, -1647439, 1000000⟩,
  ⟨true, -260, -203, 128, -1434817, 1000000⟩,
  ⟨true, -406, -349, 256, -640023, 500000⟩,
  ⟨true, -349, -292, 256, -589579, 500000⟩,
  ⟨true, -292, -235, 256, -16877, 15625⟩,
  ⟨true, -235, -178, 256, -98297, 100000⟩,
  ⟨true, -356, -299, 512, -911333, 1000000⟩,
  ⟨true, -299, -242, 512, -864161, 1000000⟩,
  ⟨true, -242, -185, 512, -408729, 500000⟩,
  ⟨true, -185, -128, 512, -771221, 1000000⟩,
  ⟨true, -128, -71, 512, -725451, 1000000⟩,
  ⟨true, -71, -14, 512, -136029, 200000⟩,
  ⟨true, -14, 43, 512, -6353, 10000⟩,
  ⟨true, 43, 100, 512, -118183, 200000⟩,
  ⟨true, 50, 107, 256, -65649, 125000⟩,
  ⟨true, 107, 164, 256, -21957, 50000⟩,
  ⟨true, 164, 221, 256, -22179, 62500⟩,
  ⟨true, 221, 278, 256, -272331, 1000000⟩,
  ⟨true, 139, 196, 128, -151719, 1000000⟩,
  ⟨true, 196, 253, 128, 3361, 1000000⟩
]

@[expose] public def schur2Strips2_1 : List Strip2 := [
  ⟨true, 506, 563, 256, 115557, 1000000⟩,
  ⟨true, 1126, 1183, 512, 170387, 1000000⟩,
  ⟨true, 1183, 1240, 512, 103241, 500000⟩,
  ⟨true, 2480, 2537, 1024, 116659, 500000⟩,
  ⟨true, 2537, 2594, 1024, 125549, 500000⟩,
  ⟨true, 1297, 1354, 512, 277603, 1000000⟩,
  ⟨true, 1354, 1411, 512, 312639, 1000000⟩,
  ⟨true, 1411, 1468, 512, 173667, 500000⟩,
  ⟨true, 734, 791, 256, 398747, 1000000⟩,
  ⟨true, 791, 848, 256, 466153, 1000000⟩,
  ⟨true, 424, 481, 128, 564901, 1000000⟩,
  ⟨true, 481, 538, 128, 692381, 1000000⟩,
  ⟨true, 269, 326, 64, 8753, 10000⟩,
  ⟨true, 163, 220, 32, 607463, 500000⟩,
  ⟨true, 220, 277, 32, 20291, 12500⟩,
  ⟨true, 277, 334, 32, 996073, 500000⟩,
  ⟨true, 167, 224, 16, 2490363, 1000000⟩,
  ⟨true, 224, 281, 16, 1540511, 500000⟩,
  ⟨true, 281, 338, 16, 903161, 250000⟩,
  ⟨true, 338, 395, 16, 4101701, 1000000⟩,
  ⟨true, 395, 452, 16, 2279189, 500000⟩,
  ⟨true, 452, 509, 16, 498937, 100000⟩,
  ⟨true, 509, 566, 16, 5399303, 1000000⟩,
  ⟨true, 566, 623, 16, 5791509, 1000000⟩,
  ⟨true, 623, 680, 16, 6168471, 1000000⟩,
  ⟨true, 680, 737, 16, 1306419, 200000⟩,
  ⟨true, 737, 794, 16, 3441941, 500000⟩,
  ⟨true, 794, 851, 16, 3612519, 500000⟩,
  ⟨true, 851, 908, 16, 1889137, 250000⟩,
  ⟨true, 908, 965, 16, 1575847, 200000⟩,
  ⟨true, 965, 1022, 16, 128028, 15625⟩,
  ⟨true, 1022, 1079, 16, 8500811, 1000000⟩
]

@[expose] public def schur2Strips2_2 : List Strip2 := [
  ⟨true, 1079, 1136, 16, 1760161, 200000⟩,
  ⟨true, 1136, 1193, 16, 454711, 50000⟩,
  ⟨true, 1193, 1250, 16, 9381451, 1000000⟩,
  ⟨true, 1250, 1307, 16, 1932569, 200000⟩,
  ⟨true, 1307, 1364, 16, 2484679, 250000⟩,
  ⟨true, 1364, 1421, 16, 2041869, 200000⟩,
  ⟨true, 1421, 1478, 16, 2094997, 200000⟩,
  ⟨true, 1478, 1535, 16, 10735869, 1000000⟩,
  ⟨true, 1535, 1592, 16, 687013, 62500⟩,
  ⟨true, 1592, 1649, 16, 2248839, 200000⟩,
  ⟨true, 1649, 1706, 16, 1149201, 100000⟩,
  ⟨true, 1706, 1763, 16, 11735819, 1000000⟩,
  ⟨true, 1763, 1820, 16, 5987887, 500000⟩,
  ⟨true, 1820, 1877, 16, 610601, 50000⟩,
  ⟨true, 1877, 1934, 16, 12444689, 1000000⟩,
  ⟨true, 1934, 1991, 16, 6336953, 500000⟩,
  ⟨true, 1991, 2048, 16, 12899789, 1000000⟩
]

public theorem schur2Header2_ok : checkHeader2 schur2Param2 = true := by
  decide +kernel

public theorem schur2Chunk2_0_ok :
    checkStripChunk2 schur2Param2 (-100) (1) (253) (128) schur2Strips2_0 = true := by
  decide +kernel

public theorem schur2Chunk2_1_ok :
    checkStripChunk2 schur2Param2 (253) (128) (1079) (16) schur2Strips2_1 = true := by
  decide +kernel

public theorem schur2Chunk2_2_ok :
    checkStripChunk2 schur2Param2 (1079) (16) (128) (1) schur2Strips2_2 = true := by
  decide +kernel

@[expose] public def schur2Strips2 : List Strip2 :=
  schur2Strips2_0 ++ schur2Strips2_1 ++ schur2Strips2_2

public theorem schur2Strips2_ok :
    checkStripChunk2 schur2Param2 (-100) 1 (128) 1 schur2Strips2 = true := by
  unfold schur2Strips2
  exact checkStripChunk2_append schur2Param2 (-100) 1 (1079) (16) (128) (1) (by decide) _ _ (checkStripChunk2_append schur2Param2 (-100) 1 (253) (128) (1079) (16) (by decide) _ _ (schur2Chunk2_0_ok) schur2Chunk2_1_ok) schur2Chunk2_2_ok

public theorem schur2Strips2_ne : schur2Strips2 ≠ [] := by
  simp [schur2Strips2, schur2Strips2_0]

@[expose] public def schur2Param3 : Schur2Params where
  thN := 4; thD := 25
  tN := 8; tD := 25
  hN := 69; hD := 100
  pStarN := 7; pStarD := 50
  JStarN := 9; JStarD := 2
  a0N := 4; a0D := 25
  beta0N := 1; beta0D := 1000000
  M := 100000000
  AN := 24964300; BN := 16282800; bN := 7499800
  CnetN := 59261000; CcertN := 59262000
  Slo := -160; Shi := 160

@[expose] public def schur2Strips3_0 : List Strip2 := [
  ⟨false, -160, -80, 1, 0, 1⟩,
  ⟨false, -80, -40, 1, 0, 1⟩,
  ⟨false, -40, -20, 1, 0, 1⟩,
  ⟨false, -20, -10, 1, 0, 1⟩,
  ⟨true, -40, -35, 4, -2728241, 500000⟩,
  ⟨true, -35, -30, 4, -4747479, 1000000⟩,
  ⟨true, -60, -55, 8, -4223657, 1000000⟩,
  ⟨true, -55, -50, 8, -3880013, 1000000⟩,
  ⟨true, -25, -20, 4, -337607, 100000⟩,
  ⟨true, -20, -15, 4, -2733643, 1000000⟩,
  ⟨true, -15, -10, 4, -267057, 125000⟩,
  ⟨true, -20, -15, 8, -1724319, 1000000⟩,
  ⟨true, -30, -25, 16, -1530567, 1000000⟩,
  ⟨true, -25, -20, 16, -1406007, 1000000⟩,
  ⟨true, -20, -15, 16, -642553, 500000⟩,
  ⟨true, -30, -25, 32, -598401, 500000⟩,
  ⟨true, -25, -20, 32, -1139047, 1000000⟩,
  ⟨true, -20, -15, 32, -1082173, 1000000⟩,
  ⟨true, -15, -10, 32, -1026167, 1000000⟩,
  ⟨true, -10, -5, 32, -48551, 50000⟩,
  ⟨true, -5, 0, 32, -916717, 1000000⟩,
  ⟨true, 0, 5, 32, -172649, 200000⟩,
  ⟨true, 5, 10, 32, -25331, 31250⟩,
  ⟨true, 5, 10, 16, -366557, 500000⟩,
  ⟨true, 10, 15, 16, -316267, 500000⟩,
  ⟨true, 15, 20, 16, -133739, 250000⟩,
  ⟨true, 10, 15, 8, -19697, 50000⟩,
  ⟨true, 15, 20, 8, -107623, 500000⟩,
  ⟨true, 40, 45, 16, -43841, 500000⟩,
  ⟨true, 90, 95, 32, -12917, 500000⟩,
  ⟨true, 95, 100, 32, 7357, 500000⟩,
  ⟨true, 200, 205, 64, 44777, 1000000⟩
]

@[expose] public def schur2Strips3_1 : List Strip2 := [
  ⟨true, 205, 210, 64, 12931, 200000⟩,
  ⟨true, 210, 215, 64, 16881, 200000⟩,
  ⟨true, 215, 220, 64, 26007, 250000⟩,
  ⟨true, 110, 115, 32, 133229, 1000000⟩,
  ⟨true, 115, 120, 32, 171733, 1000000⟩,
  ⟨true, 60, 65, 16, 57149, 250000⟩,
  ⟨true, 65, 70, 16, 37851, 125000⟩,
  ⟨true, 35, 40, 8, 410869, 1000000⟩,
  ⟨true, 20, 25, 4, 616311, 1000000⟩,
  ⟨true, 25, 30, 4, 435493, 500000⟩,
  ⟨true, 15, 20, 2, 1219441, 1000000⟩,
  ⟨true, 20, 25, 2, 409003, 250000⟩,
  ⟨true, 25, 30, 2, 25147, 12500⟩,
  ⟨true, 15, 20, 1, 39379, 15625⟩,
  ⟨true, 20, 25, 1, 1563009, 500000⟩,
  ⟨true, 25, 30, 1, 73487, 20000⟩,
  ⟨true, 30, 35, 1, 522653, 125000⟩,
  ⟨true, 35, 40, 1, 4656361, 1000000⟩,
  ⟨true, 40, 45, 1, 510611, 100000⟩,
  ⟨true, 45, 50, 1, 2767429, 500000⟩,
  ⟨true, 50, 55, 1, 5945773, 1000000⟩,
  ⟨true, 55, 60, 1, 1585307, 250000⟩,
  ⟨true, 60, 65, 1, 1344611, 200000⟩,
  ⟨true, 65, 70, 1, 7092703, 1000000⟩,
  ⟨true, 70, 75, 1, 1862837, 250000⟩,
  ⟨true, 75, 80, 1, 1949989, 250000⟩,
  ⟨true, 80, 85, 1, 8139339, 1000000⟩,
  ⟨true, 85, 90, 1, 8470187, 1000000⟩,
  ⟨true, 90, 95, 1, 2198273, 250000⟩,
  ⟨true, 95, 100, 1, 9108571, 1000000⟩,
  ⟨true, 100, 105, 1, 2354269, 250000⟩,
  ⟨true, 105, 110, 1, 9719009, 1000000⟩
]

@[expose] public def schur2Strips3_2 : List Strip2 := [
  ⟨true, 110, 115, 1, 10014729, 1000000⟩,
  ⟨true, 115, 120, 1, 5152279, 500000⟩,
  ⟨true, 120, 125, 1, 2117757, 200000⟩,
  ⟨true, 125, 130, 1, 10867677, 1000000⟩,
  ⟨true, 130, 135, 1, 2785369, 250000⟩,
  ⟨true, 135, 140, 1, 11410401, 1000000⟩,
  ⟨true, 140, 145, 1, 583733, 50000⟩,
  ⟨true, 145, 150, 1, 298361, 25000⟩,
  ⟨true, 150, 155, 1, 3047479, 250000⟩,
  ⟨true, 155, 160, 1, 12441253, 1000000⟩
]

public theorem schur2Header3_ok : checkHeader2 schur2Param3 = true := by
  decide +kernel

public theorem schur2Chunk3_0_ok :
    checkStripChunk2 schur2Param3 (-160) (1) (205) (64) schur2Strips3_0 = true := by
  decide +kernel

public theorem schur2Chunk3_1_ok :
    checkStripChunk2 schur2Param3 (205) (64) (110) (1) schur2Strips3_1 = true := by
  decide +kernel

public theorem schur2Chunk3_2_ok :
    checkStripChunk2 schur2Param3 (110) (1) (160) (1) schur2Strips3_2 = true := by
  decide +kernel

@[expose] public def schur2Strips3 : List Strip2 :=
  schur2Strips3_0 ++ schur2Strips3_1 ++ schur2Strips3_2

public theorem schur2Strips3_ok :
    checkStripChunk2 schur2Param3 (-160) 1 (160) 1 schur2Strips3 = true := by
  unfold schur2Strips3
  exact checkStripChunk2_append schur2Param3 (-160) 1 (110) (1) (160) (1) (by decide) _ _ (checkStripChunk2_append schur2Param3 (-160) 1 (205) (64) (110) (1) (by decide) _ _ (schur2Chunk3_0_ok) schur2Chunk3_1_ok) schur2Chunk3_2_ok

public theorem schur2Strips3_ne : schur2Strips3 ≠ [] := by
  simp [schur2Strips3, schur2Strips3_0]

@[expose] public def schur2Param4 : Schur2Params where
  thN := 6; thD := 25
  tN := 11; tD := 25
  hN := 41; hD := 50
  pStarN := 7; pStarD := 50
  JStarN := 9; JStarD := 2
  a0N := 4; a0D := 25
  beta0N := 1; beta0D := 1000000
  M := 100000000
  AN := 39156200; BN := 34922500; bN := 11169700
  CnetN := 75710000; CcertN := 75711000
  Slo := -140; Shi := 160

@[expose] public def schur2Strips4_0 : List Strip2 := [
  ⟨false, -140, -65, 1, 0, 1⟩,
  ⟨false, -130, -55, 2, 0, 1⟩,
  ⟨false, -110, -35, 4, 0, 1⟩,
  ⟨false, -280, -205, 32, 0, 1⟩,
  ⟨true, -410, -335, 64, -45629, 12500⟩,
  ⟨true, -670, -595, 128, -1563623, 500000⟩,
  ⟨true, -1190, -1115, 256, -717353, 250000⟩,
  ⟨true, -1115, -1040, 256, -539841, 200000⟩,
  ⟨true, -1040, -965, 256, -2530521, 1000000⟩,
  ⟨true, -965, -890, 256, -7386, 3125⟩,
  ⟨true, -890, -815, 256, -2198369, 1000000⟩,
  ⟨true, -815, -740, 256, -2035241, 1000000⟩,
  ⟨true, -740, -665, 256, -468577, 250000⟩,
  ⟨true, -665, -590, 256, -1715741, 1000000⟩,
  ⟨true, -590, -515, 256, -779853, 500000⟩,
  ⟨true, -515, -440, 256, -1406361, 1000000⟩,
  ⟨true, -440, -365, 256, -1255849, 1000000⟩,
  ⟨true, -365, -290, 256, -1108301, 1000000⟩,
  ⟨true, -290, -215, 256, -240957, 250000⟩,
  ⟨true, -430, -355, 512, -428773, 500000⟩,
  ⟨true, -355, -280, 512, -787697, 1000000⟩,
  ⟨true, -280, -205, 512, -718659, 1000000⟩,
  ⟨true, -205, -130, 512, -16261, 25000⟩,
  ⟨true, -130, -55, 512, -291521, 500000⟩,
  ⟨true, -55, 20, 512, -51647, 100000⟩,
  ⟨true, 20, 95, 512, -18029, 40000⟩,
  ⟨true, 95, 170, 512, -192903, 500000⟩,
  ⟨true, 170, 245, 512, -321713, 1000000⟩,
  ⟨true, 245, 320, 512, -64611, 250000⟩,
  ⟨true, 160, 235, 256, -82537, 500000⟩,
  ⟨true, 235, 310, 256, -43419, 1000000⟩,
  ⟨true, 310, 385, 256, 75043, 1000000⟩
]

@[expose] public def schur2Strips4_1 : List Strip2 := [
  ⟨true, 770, 845, 512, 40459, 250000⟩,
  ⟨true, 845, 920, 512, 109369, 500000⟩,
  ⟨true, 920, 995, 512, 68721, 250000⟩,
  ⟨true, 1990, 2065, 1024, 63301, 200000⟩,
  ⟨true, 2065, 2140, 1024, 344021, 1000000⟩,
  ⟨true, 2140, 2215, 1024, 74271, 200000⟩,
  ⟨true, 2215, 2290, 1024, 398509, 1000000⟩,
  ⟨true, 1145, 1220, 512, 438903, 1000000⟩,
  ⟨true, 1220, 1295, 512, 492143, 1000000⟩,
  ⟨true, 1295, 1370, 512, 544687, 1000000⟩,
  ⟨true, 685, 760, 256, 622227, 1000000⟩,
  ⟨true, 380, 455, 128, 193219, 250000⟩,
  ⟨true, 455, 530, 128, 965073, 1000000⟩,
  ⟨true, 265, 340, 64, 247297, 200000⟩,
  ⟨true, 340, 415, 64, 1570919, 1000000⟩,
  ⟨true, 415, 490, 64, 939489, 500000⟩,
  ⟨true, 245, 320, 32, 1150639, 500000⟩,
  ⟨true, 320, 395, 32, 140363, 50000⟩,
  ⟨true, 395, 470, 32, 816191, 250000⟩,
  ⟨true, 470, 545, 32, 737197, 200000⟩,
  ⟨true, 545, 620, 32, 4079061, 1000000⟩,
  ⟨true, 620, 695, 32, 1112403, 250000⟩,
  ⟨true, 695, 770, 32, 4801657, 1000000⟩,
  ⟨true, 770, 845, 32, 2569077, 500000⟩,
  ⟨true, 845, 920, 32, 5461341, 1000000⟩,
  ⟨true, 920, 995, 32, 115459, 20000⟩,
  ⟨true, 995, 1070, 32, 1518587, 250000⟩,
  ⟨true, 1070, 1145, 32, 3183319, 500000⟩,
  ⟨true, 1145, 1220, 32, 6650719, 1000000⟩,
  ⟨true, 1220, 1295, 32, 6927339, 1000000⟩,
  ⟨true, 1295, 1370, 32, 57577, 8000⟩,
  ⟨true, 1370, 1445, 32, 7460611, 1000000⟩
]

@[expose] public def schur2Strips4_2 : List Strip2 := [
  ⟨true, 1445, 1520, 32, 3859127, 500000⟩,
  ⟨true, 1520, 1595, 32, 7970453, 1000000⟩,
  ⟨true, 1595, 1670, 32, 4108777, 500000⟩,
  ⟨true, 1670, 1745, 32, 8459863, 1000000⟩,
  ⟨true, 1745, 1820, 32, 2174413, 250000⟩,
  ⟨true, 1820, 1895, 32, 2232791, 250000⟩,
  ⟨true, 1895, 1970, 32, 1145077, 125000⟩,
  ⟨true, 1970, 2045, 32, 4693103, 500000⟩,
  ⟨true, 2045, 2120, 32, 9608111, 1000000⟩,
  ⟨true, 2120, 2195, 32, 153539, 15625⟩,
  ⟨true, 2195, 2270, 32, 1004151, 100000⟩,
  ⟨true, 2270, 2345, 32, 1025329, 100000⟩,
  ⟨true, 2345, 2420, 32, 10461963, 1000000⟩,
  ⟨true, 2420, 2495, 32, 5333823, 500000⟩,
  ⟨true, 2495, 2570, 32, 10870449, 1000000⟩,
  ⟨true, 2570, 2645, 32, 11070473, 1000000⟩,
  ⟨true, 2645, 2720, 32, 2816953, 250000⟩,
  ⟨true, 2720, 2795, 32, 11462557, 1000000⟩,
  ⟨true, 2795, 2870, 32, 1165479, 100000⟩,
  ⟨true, 2870, 2945, 32, 11844591, 1000000⟩,
  ⟨true, 2945, 3020, 32, 376001, 31250⟩,
  ⟨true, 3020, 3095, 32, 381787, 31250⟩,
  ⟨true, 3095, 3170, 32, 6200057, 500000⟩,
  ⟨true, 3170, 3245, 32, 12580883, 1000000⟩,
  ⟨true, 3245, 3320, 32, 199368, 15625⟩,
  ⟨true, 3320, 3395, 32, 12936177, 1000000⟩,
  ⟨true, 3395, 3470, 32, 3277703, 250000⟩,
  ⟨true, 3470, 3545, 32, 3320877, 250000⟩,
  ⟨true, 3545, 3620, 32, 2690863, 200000⟩,
  ⟨true, 3620, 3695, 32, 13623279, 1000000⟩,
  ⟨true, 3695, 3770, 32, 2758089, 200000⟩,
  ⟨true, 3770, 3845, 32, 872241, 62500⟩
]

@[expose] public def schur2Strips4_3 : List Strip2 := [
  ⟨true, 3845, 3920, 32, 7059777, 500000⟩,
  ⟨true, 3920, 3995, 32, 14281577, 1000000⟩,
  ⟨true, 3995, 4070, 32, 3610491, 250000⟩,
  ⟨true, 4070, 4145, 32, 14600751, 1000000⟩,
  ⟨true, 4145, 4220, 32, 7378987, 500000⟩,
  ⟨true, 4220, 4295, 32, 7456833, 500000⟩,
  ⟨true, 4295, 4370, 32, 15067859, 1000000⟩,
  ⟨true, 4370, 4445, 32, 3044117, 200000⟩,
  ⟨true, 4445, 4520, 32, 4919, 320⟩,
  ⟨true, 4520, 4595, 32, 15521757, 1000000⟩,
  ⟨true, 4595, 4670, 32, 15670261, 1000000⟩,
  ⟨true, 4670, 4745, 32, 3954353, 250000⟩,
  ⟨true, 4745, 4820, 32, 7981619, 500000⟩,
  ⟨true, 4820, 4895, 32, 4026941, 250000⟩,
  ⟨true, 4895, 4970, 32, 3250203, 200000⟩,
  ⟨true, 4970, 5045, 32, 3278603, 200000⟩,
  ⟨true, 5045, 5120, 32, 16533787, 1000000⟩
]

public theorem schur2Header4_ok : checkHeader2 schur2Param4 = true := by
  decide +kernel

public theorem schur2Chunk4_0_ok :
    checkStripChunk2 schur2Param4 (-140) (1) (385) (256) schur2Strips4_0 = true := by
  decide +kernel

public theorem schur2Chunk4_1_ok :
    checkStripChunk2 schur2Param4 (385) (256) (1445) (32) schur2Strips4_1 = true := by
  decide +kernel

public theorem schur2Chunk4_2_ok :
    checkStripChunk2 schur2Param4 (1445) (32) (3845) (32) schur2Strips4_2 = true := by
  decide +kernel

public theorem schur2Chunk4_3_ok :
    checkStripChunk2 schur2Param4 (3845) (32) (160) (1) schur2Strips4_3 = true := by
  decide +kernel

@[expose] public def schur2Strips4 : List Strip2 :=
  schur2Strips4_0 ++ schur2Strips4_1 ++ schur2Strips4_2 ++ schur2Strips4_3

public theorem schur2Strips4_ok :
    checkStripChunk2 schur2Param4 (-140) 1 (160) 1 schur2Strips4 = true := by
  unfold schur2Strips4
  exact checkStripChunk2_append schur2Param4 (-140) 1 (3845) (32) (160) (1) (by decide) _ _ (checkStripChunk2_append schur2Param4 (-140) 1 (1445) (32) (3845) (32) (by decide) _ _ (checkStripChunk2_append schur2Param4 (-140) 1 (385) (256) (1445) (32) (by decide) _ _ (schur2Chunk4_0_ok) schur2Chunk4_1_ok) schur2Chunk4_2_ok) schur2Chunk4_3_ok

public theorem schur2Strips4_ne : schur2Strips4 ≠ [] := by
  simp [schur2Strips4, schur2Strips4_0]

end ThreeColorDiagonalRamseyImpl
