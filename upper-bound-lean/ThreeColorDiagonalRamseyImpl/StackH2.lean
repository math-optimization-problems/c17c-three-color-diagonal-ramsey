module

public import ThreeColorDiagonalRamseyImpl.Elementary
public import ThreeColorDiagonalRamseyImpl.OneWalk
public import ThreeColorDiagonalRamseyImpl.MultiWalk
public import ThreeColorDiagonalRamseyImpl.SchurTwo
public import ThreeColorDiagonalRamseyImpl.SchurTwoData
public import ThreeColorDiagonalRamseyImpl.SchurThree
public import ThreeColorDiagonalRamseyImpl.BootProfile
public import ThreeColorDiagonalRamseyImpl.BootData
public import ThreeColorDiagonalRamseyImpl.WalkBridge

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp


namespace ThreeColorDiagonalRamseyImpl


@[expose] public def DP : ℤ := 1000000

@[expose] public def DP2 : ℤ := 1000000000000

@[expose] public def DL : ℤ := 100000000

@[expose] public def DEXP_ARG : ℤ := 100000000000000000000

@[expose] public def DEXP_S : ℤ := 1152921504606846976

@[expose] public def certifiedH2Lines : List (ℤ × ℤ) := [
  (4000000, 1201980),
  (3800000, 1209650),
  (3600000, 1219290),
  (3400000, 1231310),
  (3200000, 1246160),
  (3100000, 1254590),
  (3000000, 1264090),
  (2900000, 1274780),
  (2800000, 1286750),
  (2700000, 1300150),
  (2600000, 1315160),
  (2550000, 1323140),
  (2500000, 1331600),
  (2450000, 1340590),
  (2400000, 1350160),
  (2350000, 1360320),
  (2300000, 1371120),
  (2250000, 1382600),
  (2200000, 1394810),
  (2150000, 1407780),
  (2100000, 1421600),
  (2050000, 1436310),
  (2000000, 1451980),
  (1950000, 1468720),
  (1900000, 1486560),
  (1850000, 1505620),
  (1800000, 1526290),
  (1750000, 1548380),
  (1700000, 1572570),
  (1650000, 1596090),
  (1600000, 1619320),
  (1500000, 1665650),
  (1400000, 1721120),
  (1300000, 1786040),
  (1200000, 1860000),
  (1100000, 1953350)
]

public lemma fin3_eq_of_012 {f g : Fin 3 → ℕ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

public lemma fin3_in_Ioo {a b c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ j : Fin 3, 0 < (![a, b, c] : Fin 3 → ℝ) j ∧ (![a, b, c] : Fin 3 → ℝ) j < 1 := by
  intro j; fin_cases j
  · exact ⟨ha0, ha1⟩
  · exact ⟨hb0, hb1⟩
  · exact ⟨hc0, hc1⟩

public lemma rect_bilinear_weights {c0 c1 v0 v1 p3 v : ℝ}
    (hc0 : c0 < c1) (hv0 : v0 < v1)
    (hp3l : c0 ≤ p3) (hp3u : p3 ≤ c1) (hvl : v0 ≤ v) (hvu : v ≤ v1) :
    ∃ w00 w01 w10 w11 : ℝ,
      0 ≤ w00 ∧ 0 ≤ w01 ∧ 0 ≤ w10 ∧ 0 ≤ w11 ∧ w00 + w01 + w10 + w11 = 1 ∧
      ∀ a0 a1 a2 a3 : ℝ,
        a0 + a1 * p3 + a2 * v + a3 * (p3 * v) =
          w00 * (a0 + a1 * c0 + a2 * v0 + a3 * (c0 * v0)) +
          w01 * (a0 + a1 * c0 + a2 * v1 + a3 * (c0 * v1)) +
          w10 * (a0 + a1 * c1 + a2 * v0 + a3 * (c1 * v0)) +
          w11 * (a0 + a1 * c1 + a2 * v1 + a3 * (c1 * v1)) := by
  have hcd : 0 < c1 - c0 := sub_pos.mpr hc0
  have hvd : 0 < v1 - v0 := sub_pos.mpr hv0
  set α : ℝ := (p3 - c0) / (c1 - c0)
  set β : ℝ := (v - v0) / (v1 - v0)
  have hα0 : 0 ≤ α := div_nonneg (by linarith only [hp3l]) (le_of_lt hcd)
  have hα1 : α ≤ 1 := (div_le_one hcd).mpr (by linarith only [hp3u])
  have hβ0 : 0 ≤ β := div_nonneg (by linarith only [hvl]) (le_of_lt hvd)
  have hβ1 : β ≤ 1 := (div_le_one hvd).mpr (by linarith only [hvu])
  refine ⟨(1 - α) * (1 - β), (1 - α) * β, α * (1 - β), α * β,
    mul_nonneg (by linarith only [hα1]) (by linarith only [hβ1]),
    mul_nonneg (by linarith only [hα1]) hβ0,
    mul_nonneg hα0 (by linarith only [hβ1]),
    mul_nonneg hα0 hβ0, by ring, fun a0 a1 a2 a3 => ?_⟩
  have hp3 : p3 = (1 - α) * c0 + α * c1 := by dsimp [α]; field_simp [ne_of_gt hcd]; ring
  have hv' : v = (1 - β) * v0 + β * v1 := by dsimp [β]; field_simp [ne_of_gt hvd]; ring
  rw [hp3, hv']; ring

public lemma convex4_lt {w00 w01 w10 w11 x00 x01 x10 x11 C : ℝ}
    (hw00 : 0 ≤ w00) (hw01 : 0 ≤ w01) (hw10 : 0 ≤ w10) (hw11 : 0 ≤ w11)
    (hsum : w00 + w01 + w10 + w11 = 1)
    (h00 : x00 < C) (h01 : x01 < C) (h10 : x10 < C) (h11 : x11 < C) :
    w00 * x00 + w01 * x01 + w10 * x10 + w11 * x11 < C := by
  set M := max (max x00 x01) (max x10 x11)
  have hM : M < C := max_lt (max_lt h00 h01) (max_lt h10 h11)
  have hx00 : x00 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx01 : x01 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx10 : x10 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hx11 : x11 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h0 := mul_le_mul_of_nonneg_left hx00 hw00
  have h1 := mul_le_mul_of_nonneg_left hx01 hw01
  have h2 := mul_le_mul_of_nonneg_left hx10 hw10
  have h3 := mul_le_mul_of_nonneg_left hx11 hw11
  have hm : w00 * M + w01 * M + w10 * M + w11 * M = M := by linear_combination M * hsum
  linarith only [h0, h1, h2, h3, hm, hM]

public lemma convex4_gt {w00 w01 w10 w11 x00 x01 x10 x11 C : ℝ}
    (hw00 : 0 ≤ w00) (hw01 : 0 ≤ w01) (hw10 : 0 ≤ w10) (hw11 : 0 ≤ w11)
    (hsum : w00 + w01 + w10 + w11 = 1)
    (h00 : C < x00) (h01 : C < x01) (h10 : C < x10) (h11 : C < x11) :
    C < w00 * x00 + w01 * x01 + w10 * x10 + w11 * x11 := by
  have h := convex4_lt hw00 hw01 hw10 hw11 hsum (neg_lt_neg h00) (neg_lt_neg h01) (neg_lt_neg h10) (neg_lt_neg h11)
  linarith only [h]

@[expose] public def checkNegLog (pN pD nlpN : ℤ) : Bool :=
  (0 < pN) && (pN < pD) && (pD * DEXP_S ≤ pN * expLB nlpN DL 12 DEXP_S)

@[expose] public def checkDivK (pN pD tN tD lmN lnN dkN : ℤ) : Bool :=
  let mN := pN * (tD - tN) + pD * tN
  let mD := pN * tD
  let nN := tD - tN
  (0 < pN) && (pN < pD) && (0 < tN) && (tN < tD) &&
  (mN * DEXP_S ≤ mD * expLB lmN DL 12 DEXP_S) &&
  (nN * DEXP_S ≤ tD * expLB lnN DL 12 DEXP_S) &&
  ((pN * tD + (pD - pN) * tN) * lmN + (pD - pN) * (tD - tN) * lnN ≤ pD * tD * dkN)

@[expose] public def checkBootDom (LN DN : ℤ) : Bool :=
  (0 < LN) && (0 < DN) &&
  (11 * DEXP_S < 10 * expLB LN DP 12 DEXP_S) &&
  (285311670611 * DEXP_S < 10000000000 * expLB (DN + 10 * LN) DP 12 DEXP_S) &&
  bootSites.all (fun q => decide (q.2 * DP ≤ DN * DFBOOT + LN * q.1 * 10000))

@[expose] public def checkWalkSplit (aN KN LN : ℤ) : Bool :=
  let ea := expLB aN DP 12 DEXP_S
  let eK := expLB KN DP 12 DEXP_S
  let eL := expLB (-LN) DP 12 DEXP_S
  (0 < aN) && (0 < KN) && (0 < LN) &&
  (0 < ea) && (0 < eK) && (0 < eL) &&
  (DEXP_S * DEXP_S * (ea + eK) < ea * eK * eL)

@[expose] public def checkH2Line (lines : List (ℤ × ℤ)) (LN DN : ℤ) (ia ib : ℕ) : Bool :=
  match lines[ia]?, lines[ib]? with
  | some (Sa, Aa), some (Sb, Ab) =>
    if ia == ib then
      (LN == Sa) && (Aa ≤ DN)
    else
      (Sa < LN) && (LN < Sb) && ((Sb - LN) * Aa + (LN - Sa) * Ab ≤ (Sb - Sa) * DN)
  | _, _ => false

@[expose] public def m2ParamOfId : ℕ → Schur2Params
  | 1 => schur2Param1
  | 2 => schur2Param2
  | 3 => schur2Param3
  | _ => schur2Param4

@[expose] public def m2StripsOfId : ℕ → List Strip2
  | 1 => schur2Strips1
  | 2 => schur2Strips2
  | 3 => schur2Strips3
  | _ => schur2Strips4

public structure CornerLog where
  nlp0 : ℤ
  nlp1 : ℤ
  nlp2 : ℤ
  lm0th : ℤ
  lm1th : ℤ
  lm2th : ℤ
  dk0th : ℤ
  dk1th : ℤ
  dk2th : ℤ
  lm0t : ℤ
  lm1t : ℤ
  dk0t : ℤ
  dk1t : ℤ
  deriving Repr

@[expose] public def CornerLog.zero : CornerLog :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[expose] public def checkMode1Exact (pN pD JN aN RN UN yN zN l1yN lyN nlpN lmzN lnzN dkzN bUbN : ℤ) : Bool :=
  let eR := expLB RN DP2 12 DEXP_S
  let eU := expLB UN DP2 12 DEXP_S
  let eB := expLB (-bUbN) DL 12 DEXP_S
  (0 < pN) && (pN < pD) && (0 < JN) && (0 < aN) && (0 < RN) && (0 < UN) &&
  (0 < yN) && (yN < DP) && (0 < zN) && (zN < DP) &&
  (0 < eR) && (0 < eU) && (0 < eB) &&
  checkNegLog pN pD nlpN &&
  (DP * DEXP_S ≤ (DP - yN) * expLB (-l1yN) DL 12 DEXP_S) &&
  (DP * DEXP_S ≤ yN * expLB (-lyN) DL 12 DEXP_S) &&
  checkDivK pN pD zN DP lmzN lnzN dkzN &&
  ((-l1yN) * zN * DP * DP + yN * (DP - zN) * DP * DL < JN * zN * (aN * DL - nlpN * DP)) &&
  ((-lyN) * DP * DP - (DP - zN) * (DP - yN) * DL + JN * dkzN * DP ≤ bUbN * DP * DP) &&
  (DEXP_S * DEXP_S * (eR + eU) < eR * eU * eB)

@[expose] public def checkMode2Corner (prof : ℕ) (J0N a0N J1N a1N u2N lnThN lnTN p0N p1N pD : ℤ)
    (cl : CornerLog) : Bool :=
  let P := m2ParamOfId prof
  let E0 := J1N * DP * cl.dk1th + J0N * DP * cl.nlp0 - J0N * a0N * DL
  let E1 := J0N * DP * cl.dk0th + J1N * DP * cl.nlp1 - J1N * a1N * DL
  let E2 := J0N * DP * cl.dk0t + J1N * DP * cl.dk1t - u2N * DL
  let d0 := expLB (-E0) DEXP_ARG 12 DEXP_S
  let d1 := expLB (-E1) DEXP_ARG 12 DEXP_S
  let d2 := expLB (-E2) DEXP_ARG 12 DEXP_S
  (1 ≤ prof) && (prof ≤ 4) &&
  (0 < pD) && (P.pStarN * pD < p0N * P.pStarD) && (p0N < pD) &&
  (P.pStarN * pD < p1N * P.pStarD) && (p1N < pD) &&
  checkNegLog p0N pD cl.nlp0 &&
  checkNegLog p1N pD cl.nlp1 &&
  checkDivK p0N pD P.thN P.thD cl.lm0th lnThN cl.dk0th &&
  checkDivK p1N pD P.thN P.thD cl.lm1th lnThN cl.dk1th &&
  checkDivK p0N pD P.tN P.tD cl.lm0t lnTN cl.dk0t &&
  checkDivK p1N pD P.tN P.tD cl.lm1t lnTN cl.dk1t &&
  (0 < d0) && (0 < d1) && (0 < d2) &&
  (P.M * P.hD * DEXP_S * (d1 * d2 + d0 * d2) + P.M * P.hN * DEXP_S * (d0 * d1) <
    P.CnetN * P.hD * d0 * d1 * d2)

@[expose] public def checkMode3Corner (J0N a0N J1N a1N J2N a2N lnThN p0N p1N p2N pD : ℤ)
    (cl : CornerLog) : Bool :=
  let E0 := (J1N * cl.dk1th + J2N * cl.dk2th + J0N * cl.nlp0) * DP - J0N * a0N * DL
  let E1 := (J0N * cl.dk0th + J2N * cl.dk2th + J1N * cl.nlp1) * DP - J1N * a1N * DL
  let E2 := (J0N * cl.dk0th + J1N * cl.dk1th + J2N * cl.nlp2) * DP - J2N * a2N * DL
  let d0 := expLB (-E0) DEXP_ARG 12 DEXP_S
  let d1 := expLB (-E1) DEXP_ARG 12 DEXP_S
  let d2 := expLB (-E2) DEXP_ARG 12 DEXP_S
  (0 < pD) &&
  (31 * pD < p0N * 200) && (p0N < pD) &&
  (31 * pD < p1N * 200) && (p1N < pD) &&
  (31 * pD < p2N * 200) && (p2N < pD) &&
  checkNegLog p0N pD cl.nlp0 &&
  checkNegLog p1N pD cl.nlp1 &&
  checkNegLog p2N pD cl.nlp2 &&
  checkDivK p0N pD 3 10 cl.lm0th lnThN cl.dk0th &&
  checkDivK p1N pD 3 10 cl.lm1th lnThN cl.dk1th &&
  checkDivK p2N pD 3 10 cl.lm2th lnThN cl.dk2th &&
  (0 < d0) && (0 < d1) && (0 < d2) &&
  (5000 * DEXP_S * (d1 * d2 + d0 * d2 + d0 * d1) < 3581 * d0 * d1 * d2)


public theorem checkNegLog_sound {pN pD nlpN : ℤ} (h : checkNegLog pN pD nlpN = true) :
    0 < (pN : ℝ) / pD ∧ (pN : ℝ) / pD < 1 ∧ -Real.log ((pN : ℝ) / pD) ≤ (nlpN : ℝ) / DL := by
  unfold checkNegLog at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hpN, hpND⟩, hexp⟩
  have hpD : (0 : ℤ) < pD := lt_trans hpN hpND
  have hpNR : (0 : ℝ) < pN := by exact_mod_cast hpN
  have hpDR : (0 : ℝ) < pD := by exact_mod_cast hpD
  have hDLR : (0 : ℝ) < DL := by unfold DL; norm_num
  have hDE : (0 : ℤ) < DEXP_S := by unfold DEXP_S; positivity
  have hDER : (0 : ℝ) < DEXP_S := by exact_mod_cast hDE
  refine ⟨div_pos hpNR hpDR, (div_lt_one hpDR).mpr (by exact_mod_cast hpND), ?_⟩
  have hinv_le : (pD : ℝ) / pN ≤ (expLB nlpN DL 12 DEXP_S : ℝ) / DEXP_S := by
    rw [div_le_div_iff₀ hpNR hDER]
    have hI : (pD : ℝ) * DEXP_S ≤ (pN : ℝ) * (expLB nlpN DL 12 DEXP_S : ℝ) := by exact_mod_cast hexp
    linarith only [hI]
  have hlb := expLB_div_le_exp nlpN DL 12 DEXP_S (by unfold DL; positivity) hDE
  have hle := le_trans hinv_le hlb
  have hlog := Real.log_le_log (div_pos hpDR hpNR) hle
  rw [Real.log_exp, Real.log_div (ne_of_gt hpDR) (ne_of_gt hpNR)] at hlog
  rw [Real.log_div (ne_of_gt hpNR) (ne_of_gt hpDR)]
  linarith only [hlog]

public theorem checkDivK_sound {pN pD tN tD lmN lnN dkN : ℤ} (h : checkDivK pN pD tN tD lmN lnN dkN = true) :
    0 < (pN : ℝ) / pD ∧ (pN : ℝ) / pD < 1 ∧ 0 < (tN : ℝ) / tD ∧ (tN : ℝ) / tD < 1 ∧
    divK ((pN : ℝ) / pD) ((tN : ℝ) / tD) ≤ (dkN : ℝ) / DL := by
  unfold checkDivK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hpN, hpND⟩, htN⟩, htND⟩, hlm⟩, hln⟩, hdk⟩
  have hpD : (0 : ℤ) < pD := lt_trans hpN hpND
  have htD : (0 : ℤ) < tD := lt_trans htN htND
  have hpNR : (0 : ℝ) < pN := by exact_mod_cast hpN
  have hpDR : (0 : ℝ) < pD := by exact_mod_cast hpD
  have htNR : (0 : ℝ) < tN := by exact_mod_cast htN
  have htDR : (0 : ℝ) < tD := by exact_mod_cast htD
  have hDLR : (0 : ℝ) < DL := by unfold DL; norm_num
  have hDE : (0 : ℤ) < DEXP_S := by unfold DEXP_S; positivity
  have hDER : (0 : ℝ) < DEXP_S := by exact_mod_cast hDE
  set p : ℝ := (pN : ℝ) / pD
  set t : ℝ := (tN : ℝ) / tD
  have hp0 : 0 < p := div_pos hpNR hpDR
  have hp1 : p < 1 := (div_lt_one hpDR).mpr (by exact_mod_cast hpND)
  have ht0 : 0 < t := div_pos htNR htDR
  have ht1 : t < 1 := (div_lt_one htDR).mpr (by exact_mod_cast htND)
  refine ⟨hp0, hp1, ht0, ht1, ?_⟩
  have h1mt : 1 - t = ((tD - tN : ℤ) : ℝ) / tD := by
    dsimp [t]; push_cast; field_simp [ne_of_gt htDR]
  have hm_eq : 1 - t + t / p = ((pN * (tD - tN) + pD * tN : ℤ) : ℝ) / ((pN * tD : ℤ) : ℝ) := by
    dsimp [p, t]; push_cast; field_simp [ne_of_gt hpNR, ne_of_gt hpDR, ne_of_gt htDR]
  have hm_pos : 0 < 1 - t + t / p := by
    have : 0 < 1 - t := sub_pos.mpr ht1
    have : 0 < t / p := div_pos ht0 hp0
    linarith
  have hlog_m : Real.log (1 - t + t / p) ≤ (lmN : ℝ) / DL := by
    refine log_le_of_expLB hm_pos lmN DL 12 DEXP_S (by unfold DL; positivity) hDE ?_
    rw [hm_eq, div_mul_eq_mul_div, div_le_iff₀ (by push_cast; positivity)]
    have hI : ((pN * (tD - tN) + pD * tN : ℤ) : ℝ) * DEXP_S ≤
        ((pN * tD : ℤ) : ℝ) * (expLB lmN DL 12 DEXP_S : ℝ) := by exact_mod_cast hlm
    linarith only [hI]
  have hlog_n : Real.log (1 - t) ≤ (lnN : ℝ) / DL := by
    refine log_le_of_expLB (sub_pos.mpr ht1) lnN DL 12 DEXP_S (by unfold DL; positivity) hDE ?_
    rw [h1mt, div_mul_eq_mul_div, div_le_iff₀ htDR]
    have hI : ((tD - tN : ℤ) : ℝ) * DEXP_S ≤ (tD : ℝ) * (expLB lnN DL 12 DEXP_S : ℝ) := by exact_mod_cast hln
    linarith only [hI]
  rw [divK_def, ite_eq_right (by linarith only [hp1] : ¬p = 1)]
  have hcm_nn : 0 ≤ p + (1 - p) * t := by nlinarith only [hp0, hp1, ht0]
  have hcn_nn : 0 ≤ (1 - p) * (1 - t) := by nlinarith only [hp1, ht1]
  have hstep : (p + (1 - p) * t) * Real.log (1 - t + t / p) + (1 - p) * (1 - t) * Real.log (1 - t) ≤
      (p + (1 - p) * t) * ((lmN : ℝ) / DL) + (1 - p) * (1 - t) * ((lnN : ℝ) / DL) :=
    add_le_add (mul_le_mul_of_nonneg_left hlog_m hcm_nn) (mul_le_mul_of_nonneg_left hlog_n hcn_nn)
  have hcomb_eq : (p + (1 - p) * t) * ((lmN : ℝ) / DL) + (1 - p) * (1 - t) * ((lnN : ℝ) / DL) =
      (((pN * tD + (pD - pN) * tN) * lmN + (pD - pN) * (tD - tN) * lnN : ℤ) : ℝ) / ((pD : ℝ) * tD * DL) := by
    dsimp [p, t]; push_cast; field_simp [ne_of_gt hpDR, ne_of_gt htDR, ne_of_gt hDLR]
  have hcomb_le : (p + (1 - p) * t) * ((lmN : ℝ) / DL) + (1 - p) * (1 - t) * ((lnN : ℝ) / DL) ≤ (dkN : ℝ) / DL := by
    rw [hcomb_eq, div_le_div_iff₀ (by positivity) hDLR]
    have hI : (((pN * tD + (pD - pN) * tN) * lmN + (pD - pN) * (tD - tN) * lnN : ℤ) : ℝ) ≤
        (pD : ℝ) * tD * dkN := by exact_mod_cast hdk
    have hm := mul_le_mul_of_nonneg_right hI (le_of_lt hDLR)
    linarith only [hm]
  exact le_trans hstep hcomb_le

public theorem checkBootDom_sound {LN DN : ℤ} (h : checkBootDom LN DN = true) :
    0 < (LN : ℝ) / DP ∧ 0 < (DN : ℝ) / DP ∧
    Real.log (11 / 10 : ℝ) < (LN : ℝ) / DP ∧
    Real.log (11 : ℝ) + 10 * Real.log (11 / 10 : ℝ) < (DN : ℝ) / DP + 10 * ((LN : ℝ) / DP) ∧
    (∀ q ∈ bootSites, (q.2 : ℝ) / DFBOOT ≤ (DN : ℝ) / DP + ((LN : ℝ) / DP) * ((q.1 : ℝ) / DBOOT)) := by
  unfold checkBootDom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hL, hD⟩, ht1⟩, ht2⟩, hall⟩
  have hDP : (0 : ℤ) < DP := by unfold DP; positivity
  have hDPR : (0 : ℝ) < DP := by exact_mod_cast hDP
  have hDE : (0 : ℤ) < DEXP_S := by unfold DEXP_S; positivity
  have hDER : (0 : ℝ) < DEXP_S := by exact_mod_cast hDE
  have hDBOOTR : (0 : ℝ) < DBOOT := by unfold DBOOT; norm_num
  have hDFBOOTR : (0 : ℝ) < DFBOOT := by unfold DFBOOT; norm_num
  refine ⟨div_pos (by exact_mod_cast hL) hDPR, div_pos (by exact_mod_cast hD) hDPR, ?_, ?_, ?_⟩
  · have hlb := expLB_div_le_exp LN DP 12 DEXP_S hDP hDE
    have hlt : (11 / 10 : ℝ) < (expLB LN DP 12 DEXP_S : ℝ) / DEXP_S := by
      rw [div_lt_div_iff₀ (by norm_num) hDER]
      have hI : (11 : ℝ) * DEXP_S < 10 * (expLB LN DP 12 DEXP_S : ℝ) := by exact_mod_cast ht1
      linarith only [hI]
    have hlog := Real.log_lt_log (by norm_num) (lt_of_lt_of_le hlt hlb)
    rwa [Real.log_exp] at hlog
  · have hlb := expLB_div_le_exp (DN + 10 * LN) DP 12 DEXP_S hDP hDE
    have hlt : (285311670611 / 10000000000 : ℝ) < (expLB (DN + 10 * LN) DP 12 DEXP_S : ℝ) / DEXP_S := by
      rw [div_lt_div_iff₀ (by norm_num) hDER]
      have hI : (285311670611 : ℝ) * DEXP_S < 10000000000 * (expLB (DN + 10 * LN) DP 12 DEXP_S : ℝ) := by
        exact_mod_cast ht2
      linarith only [hI]
    have hlog := Real.log_lt_log (by norm_num) (lt_of_lt_of_le hlt hlb)
    rw [Real.log_exp] at hlog
    have hnum : (285311670611 / 10000000000 : ℝ) = (11 : ℝ) * (11 / 10 : ℝ) ^ 10 := by norm_num
    rw [hnum, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    have hrew : ((DN + 10 * LN : ℤ) : ℝ) / DP = (DN : ℝ) / DP + 10 * ((LN : ℝ) / DP) := by
      push_cast; ring
    rw [hrew] at hlog; exact hlog
  · intro q hq
    have hI : (q.2 : ℝ) * DP ≤ (DN : ℝ) * DFBOOT + (LN : ℝ) * q.1 * 10000 := by
      exact_mod_cast hall q hq
    have hDF : (DFBOOT : ℝ) = 10000 * (DBOOT : ℝ) := by unfold DFBOOT DBOOT; norm_num
    rw [div_le_iff₀ hDFBOOTR]
    have hrew : ((DN : ℝ) / DP + (LN : ℝ) / DP * ((q.1 : ℝ) / DBOOT)) * DFBOOT =
        ((DN : ℝ) * DFBOOT + (LN : ℝ) * q.1 * 10000) / DP := by
      rw [hDF]; field_simp [ne_of_gt hDPR, ne_of_gt hDBOOTR]
    rw [hrew, le_div_iff₀ hDPR]; exact hI

public theorem checkWalkSplit_sound {aN KN LN : ℤ} (h : checkWalkSplit aN KN LN = true) :
    0 < (aN : ℝ) / DP ∧ 0 < (KN : ℝ) / DP ∧ 0 < (LN : ℝ) / DP ∧
    Real.exp (-((aN : ℝ) / DP)) + Real.exp (-((KN : ℝ) / DP)) < Real.exp (-((LN : ℝ) / DP)) := by
  unfold checkWalkSplit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨ha, hK⟩, hL⟩, hea⟩, heK⟩, heL⟩, hineq⟩
  have hDP : (0 : ℤ) < DP := by unfold DP; positivity
  have hDPR : (0 : ℝ) < DP := by exact_mod_cast hDP
  have hDE : (0 : ℤ) < DEXP_S := by unfold DEXP_S; positivity
  have hDER : (0 : ℝ) < DEXP_S := by exact_mod_cast hDE
  have heaR : (0 : ℝ) < (expLB aN DP 12 DEXP_S : ℝ) := by exact_mod_cast hea
  have heKR : (0 : ℝ) < (expLB KN DP 12 DEXP_S : ℝ) := by exact_mod_cast heK
  have heLR : (0 : ℝ) < (expLB (-LN) DP 12 DEXP_S : ℝ) := by exact_mod_cast heL
  refine ⟨div_pos (by exact_mod_cast ha) hDPR, div_pos (by exact_mod_cast hK) hDPR,
    div_pos (by exact_mod_cast hL) hDPR, ?_⟩
  have h1 : Real.exp (-((aN : ℝ) / DP)) ≤ (DEXP_S : ℝ) / (expLB aN DP 12 DEXP_S : ℝ) := by
    have hlb := expLB_div_le_exp aN DP 12 DEXP_S hDP hDE
    rw [Real.exp_neg, le_div_iff₀ heaR]
    have hm := mul_le_mul_of_nonneg_left hlb (le_of_lt (inv_pos.mpr (Real.exp_pos ((aN : ℝ) / DP))))
    rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos ((aN : ℝ) / DP)))] at hm
    have hm2 := mul_le_mul_of_nonneg_right hm (le_of_lt hDER)
    have hrew : (Real.exp ((aN : ℝ) / DP))⁻¹ * ((expLB aN DP 12 DEXP_S : ℝ) / DEXP_S) * DEXP_S =
        (Real.exp ((aN : ℝ) / DP))⁻¹ * (expLB aN DP 12 DEXP_S : ℝ) := by
      field_simp [ne_of_gt hDER]
    linarith only [hm2, hrew]
  have h2 : Real.exp (-((KN : ℝ) / DP)) ≤ (DEXP_S : ℝ) / (expLB KN DP 12 DEXP_S : ℝ) := by
    have hlb := expLB_div_le_exp KN DP 12 DEXP_S hDP hDE
    rw [Real.exp_neg, le_div_iff₀ heKR]
    have hm := mul_le_mul_of_nonneg_left hlb (le_of_lt (inv_pos.mpr (Real.exp_pos ((KN : ℝ) / DP))))
    rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos ((KN : ℝ) / DP)))] at hm
    have hm2 := mul_le_mul_of_nonneg_right hm (le_of_lt hDER)
    have hrew : (Real.exp ((KN : ℝ) / DP))⁻¹ * ((expLB KN DP 12 DEXP_S : ℝ) / DEXP_S) * DEXP_S =
        (Real.exp ((KN : ℝ) / DP))⁻¹ * (expLB KN DP 12 DEXP_S : ℝ) := by
      field_simp [ne_of_gt hDER]
    linarith only [hm2, hrew]
  have h3 : (expLB (-LN) DP 12 DEXP_S : ℝ) / DEXP_S ≤ Real.exp (-((LN : ℝ) / DP)) := by
    have hlb := expLB_div_le_exp (-LN) DP 12 DEXP_S hDP hDE
    simpa [neg_div] using hlb
  have hlt : (DEXP_S : ℝ) / (expLB aN DP 12 DEXP_S : ℝ) + (DEXP_S : ℝ) / (expLB KN DP 12 DEXP_S : ℝ) <
      (expLB (-LN) DP 12 DEXP_S : ℝ) / DEXP_S := by
    rw [div_add_div _ _ (ne_of_gt heaR) (ne_of_gt heKR), div_lt_div_iff₀ (mul_pos heaR heKR) hDER]
    have hI : (DEXP_S : ℝ) * DEXP_S * ((expLB aN DP 12 DEXP_S : ℝ) + (expLB KN DP 12 DEXP_S : ℝ)) <
        (expLB aN DP 12 DEXP_S : ℝ) * (expLB KN DP 12 DEXP_S : ℝ) * (expLB (-LN) DP 12 DEXP_S : ℝ) := by
      exact_mod_cast hineq
    linarith only [hI]
  linarith only [h1, h2, h3, hlt]

public theorem checkH2Line_sound {lines : List (ℤ × ℤ)} {LN DN : ℤ} {ia ib : ℕ}
    (hprev : ∀ i (hi : i < lines.length), H2Bound ((lines[i]).1 / DP) ((lines[i]).2 / DP))
    (h : checkH2Line lines LN DN ia ib = true) :
    H2Bound ((LN : ℝ) / DP) ((DN : ℝ) / DP) := by
  unfold checkH2Line at h
  cases ha : lines[ia]? with
  | none => simp [ha] at h
  | some pa =>
    cases hb : lines[ib]? with
    | none => simp [ha, hb] at h
    | some pb =>
      simp only [ha, hb] at h
      have hia : ia < lines.length := (List.getElem?_eq_some_iff.mp ha).1
      have hib : ib < lines.length := (List.getElem?_eq_some_iff.mp hb).1
      have hpa : lines[ia] = pa := (List.getElem?_eq_some_iff.mp ha).2
      have hpb : lines[ib] = pb := (List.getElem?_eq_some_iff.mp hb).2
      have hBa : H2Bound ((pa.1 : ℝ) / DP) ((pa.2 : ℝ) / DP) := hpa ▸ hprev ia hia
      have hBb : H2Bound ((pb.1 : ℝ) / DP) ((pb.2 : ℝ) / DP) := hpb ▸ hprev ib hib
      have hDPR : (0 : ℝ) < DP := by unfold DP; norm_num
      by_cases heq : ia = ib
      · simp only [heq, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        rcases h with ⟨hL, hA⟩
        rw [hL]
        exact hBa.mono_A (div_le_div_of_nonneg_right (by exact_mod_cast hA) (le_of_lt hDPR))
      · have hne : (ia == ib) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨hSaL, hLSb⟩, hch⟩
        have hSaLR : (pa.1 : ℝ) / DP < (LN : ℝ) / DP :=
          div_lt_div_of_pos_right (by exact_mod_cast hSaL) hDPR
        have hLSbR : (LN : ℝ) / DP < (pb.1 : ℝ) / DP :=
          div_lt_div_of_pos_right (by exact_mod_cast hLSb) hDPR
        have hchR : ((pb.1 : ℝ) / DP - (LN : ℝ) / DP) * ((pa.2 : ℝ) / DP) +
            ((LN : ℝ) / DP - (pa.1 : ℝ) / DP) * ((pb.2 : ℝ) / DP) ≤
            ((pb.1 : ℝ) / DP - (pa.1 : ℝ) / DP) * ((DN : ℝ) / DP) := by
          have hI : ((pb.1 : ℝ) - LN) * pa.2 + ((LN : ℝ) - pa.1) * pb.2 ≤ ((pb.1 : ℝ) - pa.1) * DN := by
            exact_mod_cast hch
          have hrew1 : ((pb.1 : ℝ) / DP - (LN : ℝ) / DP) * ((pa.2 : ℝ) / DP) +
              ((LN : ℝ) / DP - (pa.1 : ℝ) / DP) * ((pb.2 : ℝ) / DP) =
              (((pb.1 : ℝ) - LN) * pa.2 + ((LN : ℝ) - pa.1) * pb.2) / (DP : ℝ) ^ 2 := by ring
          have hrew2 : ((pb.1 : ℝ) / DP - (pa.1 : ℝ) / DP) * ((DN : ℝ) / DP) =
              (((pb.1 : ℝ) - pa.1) * DN) / (DP : ℝ) ^ 2 := by ring
          rw [hrew1, hrew2]
          exact div_le_div_of_nonneg_right hI (sq_nonneg _)
        exact H2Bound.chord hBa hBb hSaLR hLSbR hchR

public theorem m2Prof_certified {prof : ℕ} (h1 : 1 ≤ prof) (h4 : prof ≤ 4) :
    m2StripsOfId prof ≠ [] ∧
    checkHeader2 (m2ParamOfId prof) = true ∧
    checkStripChunk2 (m2ParamOfId prof) (m2ParamOfId prof).Slo 1 (m2ParamOfId prof).Shi 1 (m2StripsOfId prof) = true := by
  interval_cases prof
  · exact ⟨schur2Strips1_ne, schur2Header1_ok, schur2Strips1_ok⟩
  · exact ⟨schur2Strips2_ne, schur2Header2_ok, schur2Strips2_ok⟩
  · exact ⟨schur2Strips3_ne, schur2Header3_ok, schur2Strips3_ok⟩
  · exact ⟨schur2Strips4_ne, schur2Header4_ok, schur2Strips4_ok⟩

public theorem checkMode1Exact_sound {pN pD JN aN RN UN yN zN l1yN lyN nlpN lmzN lnzN dkzN bUbN : ℤ}
    (h : checkMode1Exact pN pD JN aN RN UN yN zN l1yN lyN nlpN lmzN lnzN dkzN bUbN = true) :
    let p : ℝ := (pN : ℝ) / pD
    let J : ℝ := (JN : ℝ) / DP
    let a : ℝ := (aN : ℝ) / DP
    let R : ℝ := (RN : ℝ) / DP2
    let U : ℝ := (UN : ℝ) / DP2
    let y : ℝ := (yN : ℝ) / DP
    let z : ℝ := (zN : ℝ) / DP
    0 < p ∧ p < 1 ∧ 0 < J ∧ 0 < a ∧ 0 < R ∧ 0 < U ∧ 0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1 ∧
    -Real.log (1 - y) + y * (1 - z) / z < J * (a + Real.log p) ∧
    Real.exp (-R) + Real.exp (-U) < Real.exp (-(-Real.log y - (1 - z) * (1 - y) + J * divK p z)) := by
  intro p J a R U y z
  unfold checkMode1Exact at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpN, hpND⟩, hJN⟩, haN⟩, hRN⟩, hUN⟩, hyN⟩, hyD⟩, hzN⟩, hzD⟩, heR⟩, heU⟩, heB⟩, hnlp⟩, hl1y⟩, hly⟩, hdkz⟩, ho1a⟩, hbUb⟩, hmu⟩
  have hDP : (0 : ℤ) < DP := by unfold DP; positivity
  have hDPR : (0 : ℝ) < DP := by exact_mod_cast hDP
  have hDP2 : (0 : ℤ) < DP2 := by unfold DP2; positivity
  have hDP2R : (0 : ℝ) < DP2 := by exact_mod_cast hDP2
  have hDL : (0 : ℤ) < DL := by unfold DL; positivity
  have hDLR : (0 : ℝ) < DL := by exact_mod_cast hDL
  have hDE : (0 : ℤ) < DEXP_S := by unfold DEXP_S; positivity
  have hDER : (0 : ℝ) < DEXP_S := by exact_mod_cast hDE
  obtain ⟨hp0, hp1, hnlpR⟩ := checkNegLog_sound hnlp
  obtain ⟨_, _, _, _, hdkzR⟩ := checkDivK_sound hdkz
  have hJ0 : 0 < J := div_pos (by exact_mod_cast hJN) hDPR
  have ha0 : 0 < a := div_pos (by exact_mod_cast haN) hDPR
  have hR0 : 0 < R := div_pos (by exact_mod_cast hRN) hDP2R
  have hU0 : 0 < U := div_pos (by exact_mod_cast hUN) hDP2R
  have hy0 : 0 < y := div_pos (by exact_mod_cast hyN) hDPR
  have hy1 : y < 1 := (div_lt_one hDPR).mpr (by exact_mod_cast hyD)
  have hz0 : 0 < z := div_pos (by exact_mod_cast hzN) hDPR
  have hz1 : z < 1 := (div_lt_one hDPR).mpr (by exact_mod_cast hzD)
  have h1my : 0 < 1 - y := sub_pos.mpr hy1
  have hl1y_bd : -Real.log (1 - y) ≤ -(l1yN : ℝ) / DL := by
    have hinv : (1 - y)⁻¹ ≤ (expLB (-l1yN) DL 12 DEXP_S : ℝ) / DEXP_S := by
      have h1my_eq : 1 - y = ((DP - yN : ℤ) : ℝ) / DP := by dsimp [y]; push_cast; field_simp [ne_of_gt hDPR]
      have hDPy : (0 : ℝ) < ((DP - yN : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hyD
      rw [h1my_eq, inv_div, div_le_div_iff₀ hDPy hDER]
      have hI : (DP : ℝ) * DEXP_S ≤ ((DP - yN : ℤ) : ℝ) * (expLB (-l1yN) DL 12 DEXP_S : ℝ) := by
        exact_mod_cast hl1y
      linarith only [hI]
    have hlb := expLB_div_le_exp (-l1yN) DL 12 DEXP_S hDL hDE
    have hlog := Real.log_le_log (inv_pos.mpr h1my) (le_trans hinv hlb)
    rw [Real.log_inv, Real.log_exp] at hlog; simpa [neg_div] using hlog
  have hly_bd : -Real.log y ≤ -(lyN : ℝ) / DL := by
    have hinv : y⁻¹ ≤ (expLB (-lyN) DL 12 DEXP_S : ℝ) / DEXP_S := by
      dsimp [y]; rw [inv_div, div_le_div_iff₀ (by exact_mod_cast hyN) hDER]
      have hI : (DP : ℝ) * DEXP_S ≤ (yN : ℝ) * (expLB (-lyN) DL 12 DEXP_S : ℝ) := by exact_mod_cast hly
      linarith only [hI]
    have hlb := expLB_div_le_exp (-lyN) DL 12 DEXP_S hDL hDE
    have hlog := Real.log_le_log (inv_pos.mpr hy0) (le_trans hinv hlb)
    rw [Real.log_inv, Real.log_exp] at hlog; simpa [neg_div] using hlog
  have ho1aR : -Real.log (1 - y) + y * (1 - z) / z < J * (a + Real.log p) := by
    have hI : (-(l1yN : ℝ)) * zN * DP * DP + yN * (DP - zN) * DP * DL < JN * zN * (aN * DL - nlpN * DP) := by
      exact_mod_cast ho1a
    have hzNR : (0 : ℝ) < zN := by exact_mod_cast hzN
    have hden : (0 : ℝ) < zN * DP * DP * DL := by positivity
    have h1 : -(l1yN : ℝ) / DL + y * (1 - z) / z < J * (a - (nlpN : ℝ) / DL) := by
      have hlhs : -(l1yN : ℝ) / DL + y * (1 - z) / z =
          ((-(l1yN : ℝ)) * zN * DP * DP + yN * (DP - zN) * DP * DL) / (zN * DP * DP * DL) := by
        dsimp [y, z]; field_simp [ne_of_gt hDPR, ne_of_gt hDLR, ne_of_gt hzNR]
      have hrhs : J * (a - (nlpN : ℝ) / DL) = (JN * zN * (aN * DL - nlpN * DP)) / (zN * DP * DP * DL) := by
        dsimp [J, a]; field_simp [ne_of_gt hDPR, ne_of_gt hDLR, ne_of_gt hzNR]
      rw [hlhs, hrhs]; exact div_lt_div_of_pos_right hI hden
    have h2 : J * (a - (nlpN : ℝ) / DL) ≤ J * (a + Real.log p) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnlpR]) (le_of_lt hJ0)
    linarith only [hl1y_bd, h1, h2]
  have hB_le : -Real.log y - (1 - z) * (1 - y) + J * divK p z ≤ (bUbN : ℝ) / DL := by
    have hI : (-(lyN : ℝ)) * DP * DP - (DP - zN) * (DP - yN) * DL + JN * dkzN * DP ≤ (bUbN : ℝ) * DP * DP := by
      exact_mod_cast hbUb
    have hden : (0 : ℝ) < DP * DP * DL := by positivity
    have h1 : -(lyN : ℝ) / DL - (1 - z) * (1 - y) + J * ((dkzN : ℝ) / DL) ≤ (bUbN : ℝ) / DL := by
      have hlhs : -(lyN : ℝ) / DL - (1 - z) * (1 - y) + J * ((dkzN : ℝ) / DL) =
          ((-(lyN : ℝ)) * DP * DP - (DP - zN) * (DP - yN) * DL + JN * dkzN * DP) / (DP * DP * DL) := by
        dsimp [J, y, z]; field_simp [ne_of_gt hDPR, ne_of_gt hDLR]
      have hrhs : (bUbN : ℝ) / DL = ((bUbN : ℝ) * DP * DP) / (DP * DP * DL) := by
        field_simp [ne_of_gt hDPR, ne_of_gt hDLR]
      rw [hlhs, hrhs]; exact div_le_div_of_nonneg_right hI (le_of_lt hden)
    have h2 : J * divK p z ≤ J * ((dkzN : ℝ) / DL) := mul_le_mul_of_nonneg_left hdkzR (le_of_lt hJ0)
    linarith only [hly_bd, h1, h2]
  have hmuR : Real.exp (-R) + Real.exp (-U) < Real.exp (-(-Real.log y - (1 - z) * (1 - y) + J * divK p z)) := by
    have heRR : (0 : ℝ) < (expLB RN DP2 12 DEXP_S : ℝ) := by exact_mod_cast heR
    have heUR : (0 : ℝ) < (expLB UN DP2 12 DEXP_S : ℝ) := by exact_mod_cast heU
    have heBR : (0 : ℝ) < (expLB (-bUbN) DL 12 DEXP_S : ℝ) := by exact_mod_cast heB
    have h1 : Real.exp (-R) ≤ (DEXP_S : ℝ) / (expLB RN DP2 12 DEXP_S : ℝ) := by
      have hlb := expLB_div_le_exp RN DP2 12 DEXP_S hDP2 hDE
      rw [Real.exp_neg, le_div_iff₀ heRR]
      have hm := mul_le_mul_of_nonneg_left hlb (le_of_lt (inv_pos.mpr (Real.exp_pos R)))
      rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos R))] at hm
      have hm2 := mul_le_mul_of_nonneg_right hm (le_of_lt hDER)
      have hrew : (Real.exp R)⁻¹ * ((expLB RN DP2 12 DEXP_S : ℝ) / DEXP_S) * DEXP_S =
          (Real.exp R)⁻¹ * (expLB RN DP2 12 DEXP_S : ℝ) := by field_simp [ne_of_gt hDER]
      linarith only [hm2, hrew]
    have h2 : Real.exp (-U) ≤ (DEXP_S : ℝ) / (expLB UN DP2 12 DEXP_S : ℝ) := by
      have hlb := expLB_div_le_exp UN DP2 12 DEXP_S hDP2 hDE
      rw [Real.exp_neg, le_div_iff₀ heUR]
      have hm := mul_le_mul_of_nonneg_left hlb (le_of_lt (inv_pos.mpr (Real.exp_pos U)))
      rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos U))] at hm
      have hm2 := mul_le_mul_of_nonneg_right hm (le_of_lt hDER)
      have hrew : (Real.exp U)⁻¹ * ((expLB UN DP2 12 DEXP_S : ℝ) / DEXP_S) * DEXP_S =
          (Real.exp U)⁻¹ * (expLB UN DP2 12 DEXP_S : ℝ) := by field_simp [ne_of_gt hDER]
      linarith only [hm2, hrew]
    have h3 : (expLB (-bUbN) DL 12 DEXP_S : ℝ) / DEXP_S ≤ Real.exp (-((bUbN : ℝ) / DL)) := by
      have hlb := expLB_div_le_exp (-bUbN) DL 12 DEXP_S hDL hDE; simpa [neg_div] using hlb
    have hlt : (DEXP_S : ℝ) / (expLB RN DP2 12 DEXP_S : ℝ) + (DEXP_S : ℝ) / (expLB UN DP2 12 DEXP_S : ℝ) <
        (expLB (-bUbN) DL 12 DEXP_S : ℝ) / DEXP_S := by
      rw [div_add_div _ _ (ne_of_gt heRR) (ne_of_gt heUR), div_lt_div_iff₀ (mul_pos heRR heUR) hDER]
      have hI : (DEXP_S : ℝ) * DEXP_S * ((expLB RN DP2 12 DEXP_S : ℝ) + (expLB UN DP2 12 DEXP_S : ℝ)) <
          (expLB RN DP2 12 DEXP_S : ℝ) * (expLB UN DP2 12 DEXP_S : ℝ) * (expLB (-bUbN) DL 12 DEXP_S : ℝ) := by
        exact_mod_cast hmu
      linarith only [hI]
    have h4 : Real.exp (-((bUbN : ℝ) / DL)) ≤ Real.exp (-(-Real.log y - (1 - z) * (1 - y) + J * divK p z)) :=
      Real.exp_le_exp.mpr (by linarith only [hB_le])
    linarith only [h1, h2, h3, hlt, h4]
  exact ⟨hp0, hp1, hJ0, ha0, hR0, hU0, hy0, hy1, hz0, hz1, ho1aR, hmuR⟩

public theorem checkMode2Corner_sound {prof : ℕ} {J0N a0N J1N a1N u2N lnThN lnTN p0N p1N pD : ℤ}
    {cl : CornerLog} (hJ0 : 0 < J0N) (hJ1 : 0 < J1N)
    (h : checkMode2Corner prof J0N a0N J1N a1N u2N lnThN lnTN p0N p1N pD cl = true) :
    let P := m2ParamOfId prof
    let p0 : ℝ := (p0N : ℝ) / pD
    let p1 : ℝ := (p1N : ℝ) / pD
    let J0 : ℝ := (J0N : ℝ) / DP
    let J1 : ℝ := (J1N : ℝ) / DP
    let a0 : ℝ := (a0N : ℝ) / DP
    let a1 : ℝ := (a1N : ℝ) / DP
    let u2 : ℝ := (u2N : ℝ) / DP2
    1 ≤ prof ∧ prof ≤ 4 ∧
    (P.pStarN : ℝ) / P.pStarD < p0 ∧ p0 < 1 ∧
    (P.pStarN : ℝ) / P.pStarD < p1 ∧ p1 < 1 ∧
    Real.exp (J1 * divK p1 ((P.thN : ℝ) / P.thD) - J0 * Real.log p0 - J0 * a0) +
    Real.exp (J0 * divK p0 ((P.thN : ℝ) / P.thD) - J1 * Real.log p1 - J1 * a1) +
    ((P.hN : ℝ) / P.hD) * Real.exp (J0 * divK p0 ((P.tN : ℝ) / P.tD) +
      J1 * divK p1 ((P.tN : ℝ) / P.tD) - u2) < (P.CnetN : ℝ) / P.M := by
  intro P p0 p1 J0 J1 a0 a1 u2
  unfold checkMode2Corner at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h4⟩, hpD⟩, hp0S⟩, hp0u⟩, hp1S⟩, hp1u⟩, hnlp0⟩, hnlp1⟩, hdk0th⟩, hdk1th⟩, hdk0t⟩, hdk1t⟩, hd0⟩, hd1⟩, hd2⟩, hsum⟩
  obtain ⟨hne, hhdr, hcov⟩ := m2Prof_certified h1 h4
  have hsound := schur2_cert_sound P (m2StripsOfId prof) hne hhdr hcov
  dsimp only at hsound
  have hMR : (0 : ℝ) < P.M := by
    dsimp [P]; interval_cases prof <;> (dsimp [m2ParamOfId, schur2Param1, schur2Param2, schur2Param3, schur2Param4]; norm_num)
  have hhDR : (0 : ℝ) < P.hD := by
    dsimp [P]; interval_cases prof <;> (dsimp [m2ParamOfId, schur2Param1, schur2Param2, schur2Param3, schur2Param4]; norm_num)
  have hpSDR : (0 : ℝ) < P.pStarD := by
    dsimp [P]; interval_cases prof <;> (dsimp [m2ParamOfId, schur2Param1, schur2Param2, schur2Param3, schur2Param4]; norm_num)
  have hhNR : (0 : ℝ) < P.hN := by
    dsimp [P]; interval_cases prof <;> (dsimp [m2ParamOfId, schur2Param1, schur2Param2, schur2Param3, schur2Param4]; norm_num)
  have hpDR : (0 : ℝ) < pD := by exact_mod_cast hpD
  have hDPR : (0 : ℝ) < DP := by unfold DP; norm_num
  have hDLR : (0 : ℝ) < DL := by unfold DL; norm_num
  have hDP2R : (0 : ℝ) < DP2 := by unfold DP2; norm_num
  have hDA : (0 : ℤ) < DEXP_ARG := by unfold DEXP_ARG; positivity
  have hDAR : (0 : ℝ) < DEXP_ARG := by exact_mod_cast hDA
  have hDE : (0 : ℤ) < DEXP_S := by unfold DEXP_S; positivity
  have hDER : (0 : ℝ) < DEXP_S := by exact_mod_cast hDE
  have hJ0R : 0 < J0 := div_pos (by exact_mod_cast hJ0) hDPR
  have hJ1R : 0 < J1 := div_pos (by exact_mod_cast hJ1) hDPR
  obtain ⟨_, _, hnlp0R⟩ := checkNegLog_sound hnlp0
  obtain ⟨_, _, hnlp1R⟩ := checkNegLog_sound hnlp1
  obtain ⟨_, _, _, _, hdk0thR⟩ := checkDivK_sound hdk0th
  obtain ⟨_, _, _, _, hdk1thR⟩ := checkDivK_sound hdk1th
  obtain ⟨_, _, _, _, hdk0tR⟩ := checkDivK_sound hdk0t
  obtain ⟨_, _, _, _, hdk1tR⟩ := checkDivK_sound hdk1t
  refine ⟨h1, h4, (div_lt_div_iff₀ hpSDR hpDR).mpr (by exact_mod_cast hp0S),
    (div_lt_one hpDR).mpr (by exact_mod_cast hp0u),
    (div_lt_div_iff₀ hpSDR hpDR).mpr (by exact_mod_cast hp1S),
    (div_lt_one hpDR).mpr (by exact_mod_cast hp1u), ?_⟩
  set E0 : ℤ := J1N * DP * cl.dk1th + J0N * DP * cl.nlp0 - J0N * a0N * DL
  set E1 : ℤ := J0N * DP * cl.dk0th + J1N * DP * cl.nlp1 - J1N * a1N * DL
  set E2 : ℤ := J0N * DP * cl.dk0t + J1N * DP * cl.dk1t - u2N * DL
  have hE0_le : J1 * divK p1 ((P.thN : ℝ) / P.thD) - J0 * Real.log p0 - J0 * a0 ≤ (E0 : ℝ) / DEXP_ARG := by
    have h1 := mul_le_mul_of_nonneg_left hdk1thR (le_of_lt hJ1R)
    have h2 := mul_le_mul_of_nonneg_left hnlp0R (le_of_lt hJ0R)
    have heq : J1 * ((cl.dk1th : ℝ) / DL) + J0 * ((cl.nlp0 : ℝ) / DL) - J0 * a0 = (E0 : ℝ) / DEXP_ARG := by
      dsimp [E0, J0, J1, a0]; push_cast
      have hsc : (DEXP_ARG : ℝ) = (DP : ℝ) * DP * DL := by unfold DEXP_ARG DP DL; norm_num
      rw [hsc]; field_simp [ne_of_gt hDPR, ne_of_gt hDLR]
    linarith only [h1, h2, heq]
  have hE1_le : J0 * divK p0 ((P.thN : ℝ) / P.thD) - J1 * Real.log p1 - J1 * a1 ≤ (E1 : ℝ) / DEXP_ARG := by
    have h1 := mul_le_mul_of_nonneg_left hdk0thR (le_of_lt hJ0R)
    have h2 := mul_le_mul_of_nonneg_left hnlp1R (le_of_lt hJ1R)
    have heq : J0 * ((cl.dk0th : ℝ) / DL) + J1 * ((cl.nlp1 : ℝ) / DL) - J1 * a1 = (E1 : ℝ) / DEXP_ARG := by
      dsimp [E1, J0, J1, a1]; push_cast
      have hsc : (DEXP_ARG : ℝ) = (DP : ℝ) * DP * DL := by unfold DEXP_ARG DP DL; norm_num
      rw [hsc]; field_simp [ne_of_gt hDPR, ne_of_gt hDLR]
    linarith only [h1, h2, heq]
  have hE2_le : J0 * divK p0 ((P.tN : ℝ) / P.tD) + J1 * divK p1 ((P.tN : ℝ) / P.tD) - u2 ≤ (E2 : ℝ) / DEXP_ARG := by
    have h1 := mul_le_mul_of_nonneg_left hdk0tR (le_of_lt hJ0R)
    have h2 := mul_le_mul_of_nonneg_left hdk1tR (le_of_lt hJ1R)
    have heq : J0 * ((cl.dk0t : ℝ) / DL) + J1 * ((cl.dk1t : ℝ) / DL) - u2 = (E2 : ℝ) / DEXP_ARG := by
      dsimp [E2, J0, J1, u2]; push_cast
      have hsc1 : (DEXP_ARG : ℝ) = (DP : ℝ) * DP * DL := by unfold DEXP_ARG DP DL; norm_num
      have hsc2 : (DP2 : ℝ) = (DP : ℝ) * DP := by unfold DP2 DP; norm_num
      rw [hsc1, hsc2]; field_simp [ne_of_gt hDPR, ne_of_gt hDLR]
    linarith only [h1, h2, heq]
  have he0 := le_trans (Real.exp_le_exp.mpr hE0_le) (exp_le_div_expLB E0 DEXP_ARG 12 DEXP_S hDA hDE hd0)
  have he1 := le_trans (Real.exp_le_exp.mpr hE1_le) (exp_le_div_expLB E1 DEXP_ARG 12 DEXP_S hDA hDE hd1)
  have he2 := le_trans (Real.exp_le_exp.mpr hE2_le) (exp_le_div_expLB E2 DEXP_ARG 12 DEXP_S hDA hDE hd2)
  set d0R : ℝ := (expLB (-E0) DEXP_ARG 12 DEXP_S : ℝ)
  set d1R : ℝ := (expLB (-E1) DEXP_ARG 12 DEXP_S : ℝ)
  set d2R : ℝ := (expLB (-E2) DEXP_ARG 12 DEXP_S : ℝ)
  have hd0R : 0 < d0R := by dsimp [d0R, E0]; exact_mod_cast hd0
  have hd1R : 0 < d1R := by dsimp [d1R, E1]; exact_mod_cast hd1
  have hd2R : 0 < d2R := by dsimp [d2R, E2]; exact_mod_cast hd2
  have hsum_lt : (DEXP_S : ℝ) / d0R + (DEXP_S : ℝ) / d1R + ((P.hN : ℝ) / P.hD) * ((DEXP_S : ℝ) / d2R) < (P.CnetN : ℝ) / P.M := by
    have hI : (P.M : ℝ) * P.hD * DEXP_S * (d1R * d2R + d0R * d2R) + (P.M : ℝ) * P.hN * DEXP_S * (d0R * d1R) <
        (P.CnetN : ℝ) * P.hD * d0R * d1R * d2R := by dsimp [d0R, d1R, d2R, E0, E1, E2]; exact_mod_cast hsum
    have hrew : (DEXP_S : ℝ) / d0R + (DEXP_S : ℝ) / d1R + ((P.hN : ℝ) / P.hD) * ((DEXP_S : ℝ) / d2R) =
        ((P.hD : ℝ) * DEXP_S * (d1R * d2R + d0R * d2R) + (P.hN : ℝ) * DEXP_S * (d0R * d1R)) / (P.hD * d0R * d1R * d2R) := by
      field_simp [ne_of_gt hhDR, ne_of_gt hd0R, ne_of_gt hd1R, ne_of_gt hd2R]
    rw [hrew, div_lt_div_iff₀ (by positivity) hMR]
    linarith only [hI]
  have hhpos : (0 : ℝ) < (P.hN : ℝ) / P.hD := div_pos hhNR hhDR
  have hm2 := mul_le_mul_of_nonneg_left he2 (le_of_lt hhpos)
  linarith only [he0, he1, hm2, hsum_lt]

public theorem checkMode3Corner_sound {J0N a0N J1N a1N J2N a2N lnThN p0N p1N p2N pD : ℤ}
    {cl : CornerLog} (hJ0 : 0 < J0N) (hJ1 : 0 < J1N) (hJ2 : 0 < J2N)
    (h : checkMode3Corner J0N a0N J1N a1N J2N a2N lnThN p0N p1N p2N pD cl = true) :
    let p0 : ℝ := (p0N : ℝ) / pD
    let p1 : ℝ := (p1N : ℝ) / pD
    let p2 : ℝ := (p2N : ℝ) / pD
    let J0 : ℝ := (J0N : ℝ) / DP
    let J1 : ℝ := (J1N : ℝ) / DP
    let J2 : ℝ := (J2N : ℝ) / DP
    let a0 : ℝ := (a0N : ℝ) / DP
    let a1 : ℝ := (a1N : ℝ) / DP
    let a2 : ℝ := (a2N : ℝ) / DP
    (31 / 200 : ℝ) < p0 ∧ p0 < 1 ∧
    (31 / 200 : ℝ) < p1 ∧ p1 < 1 ∧
    (31 / 200 : ℝ) < p2 ∧ p2 < 1 ∧
    Real.exp (J1 * divK p1 (3 / 10) + J2 * divK p2 (3 / 10) - J0 * Real.log p0 - J0 * a0) +
    Real.exp (J0 * divK p0 (3 / 10) + J2 * divK p2 (3 / 10) - J1 * Real.log p1 - J1 * a1) +
    Real.exp (J0 * divK p0 (3 / 10) + J1 * divK p1 (3 / 10) - J2 * Real.log p2 - J2 * a2) <
    (3581 / 5000 : ℝ) := by
  intro p0 p1 p2 J0 J1 J2 a0 a1 a2
  unfold checkMode3Corner at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpD, hp0S⟩, hp0u⟩, hp1S⟩, hp1u⟩, hp2S⟩, hp2u⟩, hnlp0⟩, hnlp1⟩, hnlp2⟩, hdk0⟩, hdk1⟩, hdk2⟩, hd0⟩, hd1⟩, hd2⟩, hsum⟩
  have hpDR : (0 : ℝ) < pD := by exact_mod_cast hpD
  have hDPR : (0 : ℝ) < DP := by unfold DP; norm_num
  have hDLR : (0 : ℝ) < DL := by unfold DL; norm_num
  have hDA : (0 : ℤ) < DEXP_ARG := by unfold DEXP_ARG; positivity
  have hDE : (0 : ℤ) < DEXP_S := by unfold DEXP_S; positivity
  have hDER : (0 : ℝ) < DEXP_S := by exact_mod_cast hDE
  have hJ0R : 0 < J0 := div_pos (by exact_mod_cast hJ0) hDPR
  have hJ1R : 0 < J1 := div_pos (by exact_mod_cast hJ1) hDPR
  have hJ2R : 0 < J2 := div_pos (by exact_mod_cast hJ2) hDPR
  obtain ⟨_, _, hnlp0R⟩ := checkNegLog_sound hnlp0
  obtain ⟨_, _, hnlp1R⟩ := checkNegLog_sound hnlp1
  obtain ⟨_, _, hnlp2R⟩ := checkNegLog_sound hnlp2
  obtain ⟨_, _, _, _, hdk0R⟩ := checkDivK_sound hdk0
  obtain ⟨_, _, _, _, hdk1R⟩ := checkDivK_sound hdk1
  obtain ⟨_, _, _, _, hdk2R⟩ := checkDivK_sound hdk2
  have h310 : ((3 : ℤ) : ℝ) / ((10 : ℤ) : ℝ) = (3 / 10 : ℝ) := by norm_num
  rw [h310] at hdk0R hdk1R hdk2R
  refine ⟨(div_lt_div_iff₀ (by norm_num) hpDR).mpr (by exact_mod_cast hp0S),
    (div_lt_one hpDR).mpr (by exact_mod_cast hp0u),
    (div_lt_div_iff₀ (by norm_num) hpDR).mpr (by exact_mod_cast hp1S),
    (div_lt_one hpDR).mpr (by exact_mod_cast hp1u),
    (div_lt_div_iff₀ (by norm_num) hpDR).mpr (by exact_mod_cast hp2S),
    (div_lt_one hpDR).mpr (by exact_mod_cast hp2u), ?_⟩
  set E0 : ℤ := (J1N * cl.dk1th + J2N * cl.dk2th + J0N * cl.nlp0) * DP - J0N * a0N * DL
  set E1 : ℤ := (J0N * cl.dk0th + J2N * cl.dk2th + J1N * cl.nlp1) * DP - J1N * a1N * DL
  set E2 : ℤ := (J0N * cl.dk0th + J1N * cl.dk1th + J2N * cl.nlp2) * DP - J2N * a2N * DL
  have hsc : (DEXP_ARG : ℝ) = (DP : ℝ) * DP * DL := by unfold DEXP_ARG DP DL; norm_num
  have hE0_le : J1 * divK p1 (3 / 10) + J2 * divK p2 (3 / 10) - J0 * Real.log p0 - J0 * a0 ≤ (E0 : ℝ) / DEXP_ARG := by
    have h1 := mul_le_mul_of_nonneg_left hdk1R (le_of_lt hJ1R)
    have h2 := mul_le_mul_of_nonneg_left hdk2R (le_of_lt hJ2R)
    have h3 := mul_le_mul_of_nonneg_left hnlp0R (le_of_lt hJ0R)
    have heq : J1 * ((cl.dk1th : ℝ) / DL) + J2 * ((cl.dk2th : ℝ) / DL) + J0 * ((cl.nlp0 : ℝ) / DL) - J0 * a0 =
        (E0 : ℝ) / DEXP_ARG := by
      dsimp [E0, J0, J1, J2, a0]; push_cast; rw [hsc]; field_simp [ne_of_gt hDPR, ne_of_gt hDLR]
    linarith only [h1, h2, h3, heq]
  have hE1_le : J0 * divK p0 (3 / 10) + J2 * divK p2 (3 / 10) - J1 * Real.log p1 - J1 * a1 ≤ (E1 : ℝ) / DEXP_ARG := by
    have h1 := mul_le_mul_of_nonneg_left hdk0R (le_of_lt hJ0R)
    have h2 := mul_le_mul_of_nonneg_left hdk2R (le_of_lt hJ2R)
    have h3 := mul_le_mul_of_nonneg_left hnlp1R (le_of_lt hJ1R)
    have heq : J0 * ((cl.dk0th : ℝ) / DL) + J2 * ((cl.dk2th : ℝ) / DL) + J1 * ((cl.nlp1 : ℝ) / DL) - J1 * a1 =
        (E1 : ℝ) / DEXP_ARG := by
      dsimp [E1, J0, J1, J2, a1]; push_cast; rw [hsc]; field_simp [ne_of_gt hDPR, ne_of_gt hDLR]
    linarith only [h1, h2, h3, heq]
  have hE2_le : J0 * divK p0 (3 / 10) + J1 * divK p1 (3 / 10) - J2 * Real.log p2 - J2 * a2 ≤ (E2 : ℝ) / DEXP_ARG := by
    have h1 := mul_le_mul_of_nonneg_left hdk0R (le_of_lt hJ0R)
    have h2 := mul_le_mul_of_nonneg_left hdk1R (le_of_lt hJ1R)
    have h3 := mul_le_mul_of_nonneg_left hnlp2R (le_of_lt hJ2R)
    have heq : J0 * ((cl.dk0th : ℝ) / DL) + J1 * ((cl.dk1th : ℝ) / DL) + J2 * ((cl.nlp2 : ℝ) / DL) - J2 * a2 =
        (E2 : ℝ) / DEXP_ARG := by
      dsimp [E2, J0, J1, J2, a2]; push_cast; rw [hsc]; field_simp [ne_of_gt hDPR, ne_of_gt hDLR]
    linarith only [h1, h2, h3, heq]
  have he0 := le_trans (Real.exp_le_exp.mpr hE0_le) (exp_le_div_expLB E0 DEXP_ARG 12 DEXP_S hDA hDE hd0)
  have he1 := le_trans (Real.exp_le_exp.mpr hE1_le) (exp_le_div_expLB E1 DEXP_ARG 12 DEXP_S hDA hDE hd1)
  have he2 := le_trans (Real.exp_le_exp.mpr hE2_le) (exp_le_div_expLB E2 DEXP_ARG 12 DEXP_S hDA hDE hd2)
  set d0R : ℝ := (expLB (-E0) DEXP_ARG 12 DEXP_S : ℝ)
  set d1R : ℝ := (expLB (-E1) DEXP_ARG 12 DEXP_S : ℝ)
  set d2R : ℝ := (expLB (-E2) DEXP_ARG 12 DEXP_S : ℝ)
  have hd0R : 0 < d0R := by dsimp [d0R, E0]; exact_mod_cast hd0
  have hd1R : 0 < d1R := by dsimp [d1R, E1]; exact_mod_cast hd1
  have hd2R : 0 < d2R := by dsimp [d2R, E2]; exact_mod_cast hd2
  have hsum_lt : (DEXP_S : ℝ) / d0R + (DEXP_S : ℝ) / d1R + (DEXP_S : ℝ) / d2R < (3581 / 5000 : ℝ) := by
    have hI : (5000 : ℝ) * DEXP_S * (d1R * d2R + d0R * d2R + d0R * d1R) < 3581 * d0R * d1R * d2R := by
      dsimp [d0R, d1R, d2R, E0, E1, E2]; exact_mod_cast hsum
    have hrew : (DEXP_S : ℝ) / d0R + (DEXP_S : ℝ) / d1R + (DEXP_S : ℝ) / d2R =
        (DEXP_S * (d1R * d2R + d0R * d2R + d0R * d1R)) / (d0R * d1R * d2R) := by
      field_simp [ne_of_gt hd0R, ne_of_gt hd1R, ne_of_gt hd2R]
    rw [hrew, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hI]
  linarith only [he0, he1, he2, hsum_lt]


private lemma continuousAt_divK_p {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ContinuousAt (fun q : ℝ => divK q t) p := by
  have hev : (fun q : ℝ => divK q t) =ᶠ[nhds p]
      (fun q : ℝ => (q + (1 - q) * t) * Real.log (1 - t + t / q) + (1 - q) * (1 - t) * Real.log (1 - t)) := by
    filter_upwards [eventually_lt_nhds hp1] with q hq
    rw [divK_def, ite_eq_right (ne_of_lt hq)]
  rw [continuousAt_congr hev]
  have hm_pos : 0 < 1 - t + t / p := by
    have : 0 < 1 - t := sub_pos.mpr ht1
    have : 0 < t / p := div_pos ht0 hp0
    linarith
  have hc1 : ContinuousAt (fun q : ℝ => 1 - t + t / q) p :=
    continuousAt_const.add (continuousAt_const.div continuousAt_id (ne_of_gt hp0))
  have hc2 : ContinuousAt (fun q : ℝ => Real.log (1 - t + t / q)) p :=
    hc1.log (ne_of_gt hm_pos)
  exact ((continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)).mul hc2).add
    (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).mul continuousAt_const)

public theorem mode2_cost_convex {th t h J0 J1 u0 u1 u2 : ℝ}
    (hth0 : 0 < th) (hth1 : th < 1) (ht0 : 0 < t) (ht1 : t < 1) (hh0 : 0 < h)
    (hJ0 : 0 < J0) (hJ1 : 0 < J1) :
    ∀ x y : Fin 3 → ℝ, (∀ j, 0 < x j ∧ x j < 1) → (∀ j, 0 < y j ∧ y j < 1) →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (Real.exp (J1 * divK (a * x 1 + b * y 1) th - J0 * Real.log (a * x 0 + b * y 0) - u0) +
         Real.exp (J0 * divK (a * x 0 + b * y 0) th - J1 * Real.log (a * x 1 + b * y 1) - u1) +
         h * Real.exp (J0 * divK (a * x 0 + b * y 0) t + J1 * divK (a * x 1 + b * y 1) t - u2)) ≤
        a * (Real.exp (J1 * divK (x 1) th - J0 * Real.log (x 0) - u0) +
             Real.exp (J0 * divK (x 0) th - J1 * Real.log (x 1) - u1) +
             h * Real.exp (J0 * divK (x 0) t + J1 * divK (x 1) t - u2)) +
        b * (Real.exp (J1 * divK (y 1) th - J0 * Real.log (y 0) - u0) +
             Real.exp (J0 * divK (y 0) th - J1 * Real.log (y 1) - u1) +
             h * Real.exp (J0 * divK (y 0) t + J1 * divK (y 1) t - u2)) := by
  intro x y hx hy a b ha hb hab
  have hKth := divK_convexOn_p hth0 hth1
  have hKt := divK_convexOn_p ht0 ht1
  have hnl := convexOn_neg_log
  have h0th : divK (a * x 0 + b * y 0) th ≤ a * divK (x 0) th + b * divK (y 0) th := by
    simpa [smul_eq_mul] using hKth.2 (hx 0) (hy 0) ha hb hab
  have h1th : divK (a * x 1 + b * y 1) th ≤ a * divK (x 1) th + b * divK (y 1) th := by
    simpa [smul_eq_mul] using hKth.2 (hx 1) (hy 1) ha hb hab
  have h0t : divK (a * x 0 + b * y 0) t ≤ a * divK (x 0) t + b * divK (y 0) t := by
    simpa [smul_eq_mul] using hKt.2 (hx 0) (hy 0) ha hb hab
  have h1t : divK (a * x 1 + b * y 1) t ≤ a * divK (x 1) t + b * divK (y 1) t := by
    simpa [smul_eq_mul] using hKt.2 (hx 1) (hy 1) ha hb hab
  have hnl0 : -Real.log (a * x 0 + b * y 0) ≤ a * (-Real.log (x 0)) + b * (-Real.log (y 0)) := by
    simpa [smul_eq_mul] using hnl.2 (hx 0).1 (hy 0).1 ha hb hab
  have hnl1 : -Real.log (a * x 1 + b * y 1) ≤ a * (-Real.log (x 1)) + b * (-Real.log (y 1)) := by
    simpa [smul_eq_mul] using hnl.2 (hx 1).1 (hy 1).1 ha hb hab
  have he0 : Real.exp (J1 * divK (a * x 1 + b * y 1) th - J0 * Real.log (a * x 0 + b * y 0) - u0) ≤
      a * Real.exp (J1 * divK (x 1) th - J0 * Real.log (x 0) - u0) +
      b * Real.exp (J1 * divK (y 1) th - J0 * Real.log (y 0) - u0) := by
    have harg : J1 * divK (a * x 1 + b * y 1) th - J0 * Real.log (a * x 0 + b * y 0) - u0 ≤
        a * (J1 * divK (x 1) th - J0 * Real.log (x 0) - u0) +
        b * (J1 * divK (y 1) th - J0 * Real.log (y 0) - u0) := by
      have m1 := mul_le_mul_of_nonneg_left h1th (le_of_lt hJ1)
      have m2 := mul_le_mul_of_nonneg_left hnl0 (le_of_lt hJ0)
      have hu : -u0 = a * (-u0) + b * (-u0) := by linear_combination -u0 * hab.symm
      linarith only [m1, m2, hu]
    exact le_trans (Real.exp_le_exp.mpr harg) (by simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  have he1 : Real.exp (J0 * divK (a * x 0 + b * y 0) th - J1 * Real.log (a * x 1 + b * y 1) - u1) ≤
      a * Real.exp (J0 * divK (x 0) th - J1 * Real.log (x 1) - u1) +
      b * Real.exp (J0 * divK (y 0) th - J1 * Real.log (y 1) - u1) := by
    have harg : J0 * divK (a * x 0 + b * y 0) th - J1 * Real.log (a * x 1 + b * y 1) - u1 ≤
        a * (J0 * divK (x 0) th - J1 * Real.log (x 1) - u1) +
        b * (J0 * divK (y 0) th - J1 * Real.log (y 1) - u1) := by
      have m1 := mul_le_mul_of_nonneg_left h0th (le_of_lt hJ0)
      have m2 := mul_le_mul_of_nonneg_left hnl1 (le_of_lt hJ1)
      have hu : -u1 = a * (-u1) + b * (-u1) := by linear_combination -u1 * hab.symm
      linarith only [m1, m2, hu]
    exact le_trans (Real.exp_le_exp.mpr harg) (by simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  have he2 : Real.exp (J0 * divK (a * x 0 + b * y 0) t + J1 * divK (a * x 1 + b * y 1) t - u2) ≤
      a * Real.exp (J0 * divK (x 0) t + J1 * divK (x 1) t - u2) +
      b * Real.exp (J0 * divK (y 0) t + J1 * divK (y 1) t - u2) := by
    have harg : J0 * divK (a * x 0 + b * y 0) t + J1 * divK (a * x 1 + b * y 1) t - u2 ≤
        a * (J0 * divK (x 0) t + J1 * divK (x 1) t - u2) +
        b * (J0 * divK (y 0) t + J1 * divK (y 1) t - u2) := by
      have m1 := mul_le_mul_of_nonneg_left h0t (le_of_lt hJ0)
      have m2 := mul_le_mul_of_nonneg_left h1t (le_of_lt hJ1)
      have hu : -u2 = a * (-u2) + b * (-u2) := by linear_combination -u2 * hab.symm
      linarith only [m1, m2, hu]
    exact le_trans (Real.exp_le_exp.mpr harg) (by simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  have hm2 := mul_le_mul_of_nonneg_left he2 (le_of_lt hh0)
  linarith only [he0, he1, hm2]

public theorem mode3_cost_convex {J0 J1 J2 u0 u1 u2 : ℝ}
    (hJ0 : 0 < J0) (hJ1 : 0 < J1) (hJ2 : 0 < J2) :
    ∀ x y : Fin 3 → ℝ, (∀ j, 0 < x j ∧ x j < 1) → (∀ j, 0 < y j ∧ y j < 1) →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (Real.exp (J1 * divK (a * x 1 + b * y 1) (3 / 10) + J2 * divK (a * x 2 + b * y 2) (3 / 10) - J0 * Real.log (a * x 0 + b * y 0) - u0) +
         Real.exp (J0 * divK (a * x 0 + b * y 0) (3 / 10) + J2 * divK (a * x 2 + b * y 2) (3 / 10) - J1 * Real.log (a * x 1 + b * y 1) - u1) +
         Real.exp (J0 * divK (a * x 0 + b * y 0) (3 / 10) + J1 * divK (a * x 1 + b * y 1) (3 / 10) - J2 * Real.log (a * x 2 + b * y 2) - u2)) ≤
        a * (Real.exp (J1 * divK (x 1) (3 / 10) + J2 * divK (x 2) (3 / 10) - J0 * Real.log (x 0) - u0) +
             Real.exp (J0 * divK (x 0) (3 / 10) + J2 * divK (x 2) (3 / 10) - J1 * Real.log (x 1) - u1) +
             Real.exp (J0 * divK (x 0) (3 / 10) + J1 * divK (x 1) (3 / 10) - J2 * Real.log (x 2) - u2)) +
        b * (Real.exp (J1 * divK (y 1) (3 / 10) + J2 * divK (y 2) (3 / 10) - J0 * Real.log (y 0) - u0) +
             Real.exp (J0 * divK (y 0) (3 / 10) + J2 * divK (y 2) (3 / 10) - J1 * Real.log (y 1) - u1) +
             Real.exp (J0 * divK (y 0) (3 / 10) + J1 * divK (y 1) (3 / 10) - J2 * Real.log (y 2) - u2)) := by
  intro x y hx hy a b ha hb hab
  have hK := divK_convexOn_p (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) < 1)
  have hnl := convexOn_neg_log
  have h0k : divK (a * x 0 + b * y 0) (3 / 10) ≤ a * divK (x 0) (3 / 10) + b * divK (y 0) (3 / 10) := by
    simpa [smul_eq_mul] using hK.2 (hx 0) (hy 0) ha hb hab
  have h1k : divK (a * x 1 + b * y 1) (3 / 10) ≤ a * divK (x 1) (3 / 10) + b * divK (y 1) (3 / 10) := by
    simpa [smul_eq_mul] using hK.2 (hx 1) (hy 1) ha hb hab
  have h2k : divK (a * x 2 + b * y 2) (3 / 10) ≤ a * divK (x 2) (3 / 10) + b * divK (y 2) (3 / 10) := by
    simpa [smul_eq_mul] using hK.2 (hx 2) (hy 2) ha hb hab
  have hnl0 : -Real.log (a * x 0 + b * y 0) ≤ a * (-Real.log (x 0)) + b * (-Real.log (y 0)) := by
    simpa [smul_eq_mul] using hnl.2 (hx 0).1 (hy 0).1 ha hb hab
  have hnl1 : -Real.log (a * x 1 + b * y 1) ≤ a * (-Real.log (x 1)) + b * (-Real.log (y 1)) := by
    simpa [smul_eq_mul] using hnl.2 (hx 1).1 (hy 1).1 ha hb hab
  have hnl2 : -Real.log (a * x 2 + b * y 2) ≤ a * (-Real.log (x 2)) + b * (-Real.log (y 2)) := by
    simpa [smul_eq_mul] using hnl.2 (hx 2).1 (hy 2).1 ha hb hab
  have step : ∀ (c1 c2 c3 d1 d2 d3 u : ℝ),
      c1 + c2 + c3 - u ≤ a * (d1 + d2 + d3 - u) + b * (0 : ℝ) → True := fun _ _ _ _ _ _ _ _ => trivial
  have he0 : Real.exp (J1 * divK (a * x 1 + b * y 1) (3 / 10) + J2 * divK (a * x 2 + b * y 2) (3 / 10) - J0 * Real.log (a * x 0 + b * y 0) - u0) ≤
      a * Real.exp (J1 * divK (x 1) (3 / 10) + J2 * divK (x 2) (3 / 10) - J0 * Real.log (x 0) - u0) +
      b * Real.exp (J1 * divK (y 1) (3 / 10) + J2 * divK (y 2) (3 / 10) - J0 * Real.log (y 0) - u0) := by
    have harg : J1 * divK (a * x 1 + b * y 1) (3 / 10) + J2 * divK (a * x 2 + b * y 2) (3 / 10) - J0 * Real.log (a * x 0 + b * y 0) - u0 ≤
        a * (J1 * divK (x 1) (3 / 10) + J2 * divK (x 2) (3 / 10) - J0 * Real.log (x 0) - u0) +
        b * (J1 * divK (y 1) (3 / 10) + J2 * divK (y 2) (3 / 10) - J0 * Real.log (y 0) - u0) := by
      have m1 := mul_le_mul_of_nonneg_left h1k (le_of_lt hJ1)
      have m2 := mul_le_mul_of_nonneg_left h2k (le_of_lt hJ2)
      have m3 := mul_le_mul_of_nonneg_left hnl0 (le_of_lt hJ0)
      have hu : -u0 = a * (-u0) + b * (-u0) := by linear_combination -u0 * hab.symm
      linarith only [m1, m2, m3, hu]
    exact le_trans (Real.exp_le_exp.mpr harg) (by simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  have he1 : Real.exp (J0 * divK (a * x 0 + b * y 0) (3 / 10) + J2 * divK (a * x 2 + b * y 2) (3 / 10) - J1 * Real.log (a * x 1 + b * y 1) - u1) ≤
      a * Real.exp (J0 * divK (x 0) (3 / 10) + J2 * divK (x 2) (3 / 10) - J1 * Real.log (x 1) - u1) +
      b * Real.exp (J0 * divK (y 0) (3 / 10) + J2 * divK (y 2) (3 / 10) - J1 * Real.log (y 1) - u1) := by
    have harg : J0 * divK (a * x 0 + b * y 0) (3 / 10) + J2 * divK (a * x 2 + b * y 2) (3 / 10) - J1 * Real.log (a * x 1 + b * y 1) - u1 ≤
        a * (J0 * divK (x 0) (3 / 10) + J2 * divK (x 2) (3 / 10) - J1 * Real.log (x 1) - u1) +
        b * (J0 * divK (y 0) (3 / 10) + J2 * divK (y 2) (3 / 10) - J1 * Real.log (y 1) - u1) := by
      have m1 := mul_le_mul_of_nonneg_left h0k (le_of_lt hJ0)
      have m2 := mul_le_mul_of_nonneg_left h2k (le_of_lt hJ2)
      have m3 := mul_le_mul_of_nonneg_left hnl1 (le_of_lt hJ1)
      have hu : -u1 = a * (-u1) + b * (-u1) := by linear_combination -u1 * hab.symm
      linarith only [m1, m2, m3, hu]
    exact le_trans (Real.exp_le_exp.mpr harg) (by simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  have he2 : Real.exp (J0 * divK (a * x 0 + b * y 0) (3 / 10) + J1 * divK (a * x 1 + b * y 1) (3 / 10) - J2 * Real.log (a * x 2 + b * y 2) - u2) ≤
      a * Real.exp (J0 * divK (x 0) (3 / 10) + J1 * divK (x 1) (3 / 10) - J2 * Real.log (x 2) - u2) +
      b * Real.exp (J0 * divK (y 0) (3 / 10) + J1 * divK (y 1) (3 / 10) - J2 * Real.log (y 2) - u2) := by
    have harg : J0 * divK (a * x 0 + b * y 0) (3 / 10) + J1 * divK (a * x 1 + b * y 1) (3 / 10) - J2 * Real.log (a * x 2 + b * y 2) - u2 ≤
        a * (J0 * divK (x 0) (3 / 10) + J1 * divK (x 1) (3 / 10) - J2 * Real.log (x 2) - u2) +
        b * (J0 * divK (y 0) (3 / 10) + J1 * divK (y 1) (3 / 10) - J2 * Real.log (y 2) - u2) := by
      have m1 := mul_le_mul_of_nonneg_left h0k (le_of_lt hJ0)
      have m2 := mul_le_mul_of_nonneg_left h1k (le_of_lt hJ1)
      have m3 := mul_le_mul_of_nonneg_left hnl2 (le_of_lt hJ2)
      have hu : -u2 = a * (-u2) + b * (-u2) := by linear_combination -u2 * hab.symm
      linarith only [m1, m2, m3, hu]
    exact le_trans (Real.exp_le_exp.mpr harg) (by simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  linarith only [he0, he1, he2]

public theorem compact_mode1_lift {p_min y z J a b1 b2 f : ℝ}
    (hp0 : 0 < p_min) (hp1 : p_min < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hJ0 : 0 < J) (hf0 : 0 < f)
    (ho1a : -Real.log (1 - y) + y * (1 - z) / z < J * (a + Real.log p_min))
    (ho1b : Real.exp (-b1) + Real.exp (-b2) <
      Real.exp (-(-Real.log y - (1 - z) * (1 - y) + J * divK p_min z))) :
    ∃ (C0 : ℝ), 0 < C0 ∧
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (W X0 : Finset α), 2 ≤ W.card → X0 ⊆ W →
          f * (W.card : ℝ) ≤ (X0.card : ℝ) →
          (∀ v ∈ X0, p_min * ((W.card : ℝ) - 1) ≤ ((colorNbhd c W 0 v).card : ℝ)) →
          ∀ Dstar : ℝ,
            (∀ (h0 h1 h2 : ℕ) (X' Y' : Finset α),
              OneWalk c W W h0 h1 h2 X' Y' →
              J * a * h0 + b1 * h1 + b2 * h2 + J * Real.log (Y'.card : ℝ) ≤ Dstar) →
            (1 + J) * Real.log (W.card : ℝ) ≤ Dstar + C0 := by
  have hc_a : ContinuousAt (fun p : ℝ => J * (a + Real.log p)) p_min :=
    continuousAt_const.mul (continuousAt_const.add (Real.continuousAt_log (ne_of_gt hp0)))
  have hc_b : ContinuousAt (fun p : ℝ => Real.exp (-(-Real.log y - (1 - z) * (1 - y) + J * divK p z))) p_min :=
    Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.add (continuousAt_const.mul (continuousAt_divK_p hp0 hp1 hz0 hz1))).neg)
  have hev_a := hc_a.eventually (lt_mem_nhds ho1a)
  have hev_b := hc_b.eventually (lt_mem_nhds ho1b)
  have hev_pos := eventually_gt_nhds hp0
  obtain ⟨r, hr0, hr_ball⟩ := Metric.mem_nhds_iff.mp (hev_a.and (hev_b.and hev_pos))
  set δ : ℝ := min (r / 4) (p_min / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  set p' : ℝ := p_min - 2 * δ
  have hp'_ball : p' ∈ Metric.ball p_min r := by
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : |p' - p_min| = 2 * δ := by dsimp [p']; rw [show p_min - 2 * δ - p_min = -(2 * δ) by ring, abs_neg, abs_of_pos (by linarith)]
    rw [h1]; linarith only [min_le_left (r / 4) (p_min / 4), hr0]
  obtain ⟨ho1a', ho1b', hp'0⟩ := hr_ball hp'_ball
  have hp'1 : p' < 1 := by dsimp [p']; linarith only [hp1, hδ0]
  obtain ⟨C1, hC1, hrun⟩ := one_walk_bound hp'0 hp'1 hy0 hy1 hz0 hz1 hJ0 hf0 hδ0 ho1a' ho1b'
  set Ncut : ℝ := max 2 (1 / δ)
  set C0 : ℝ := max C1 ((1 + J) * Real.log Ncut + 1)
  refine ⟨C0, lt_of_lt_of_le hC1 (le_max_left _ _), fun {α} _ c hsym W X0 hW2 hX0W hX0f hdeg Dstar hDstar => ?_⟩
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hsmall : (W.card : ℝ) ≤ Ncut
  ·
    have hnil := hDstar 0 0 0 W W (OneWalk.nil hWne hWne)
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_add] at hnil
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hWne.card_pos
    have hlogW : Real.log W.card ≤ Real.log Ncut := Real.log_le_log hWpos hsmall
    have hC0ge : (1 + J) * Real.log Ncut + 1 ≤ C0 := le_max_right _ _
    have h1 : Real.log W.card ≤ Real.log Ncut := hlogW
    have h2 : J * Real.log W.card ≤ Dstar := hnil
    have hN1 : 0 ≤ Real.log Ncut := Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 (1 / δ)))
    nlinarith only [h1, h2, hC0ge, hJ0, hN1]
  · push Not at hsmall
    have hN_gt : 1 / δ < (W.card : ℝ) := lt_of_le_of_lt (le_max_right _ _) hsmall
    have hsub : X0 ⊆ W.filter fun i => (p' + δ) * (W.card : ℝ) ≤ ((colorNbhd c W 0 i).card : ℝ) := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨hX0W hv, ?_⟩
      have hd := hdeg v hv
      have h1 : 1 < δ * (W.card : ℝ) := by
        have := (div_lt_iff₀ hδ0).mp hN_gt; linarith only [this]
      have h2 : (p' + δ) * (W.card : ℝ) ≤ p_min * ((W.card : ℝ) - 1) := by
        dsimp [p']; nlinarith only [h1, hp1, hδ0]
      linarith only [hd, h2]
    have hfilt : f * (W.card : ℝ) ≤ ((W.filter fun i => (p' + δ) * (W.card : ℝ) ≤ ((colorNbhd c W 0 i).card : ℝ)).card : ℝ) :=
      le_trans hX0f (by exact_mod_cast Finset.card_le_card hsub)
    obtain ⟨h0, h1, h2, X', Y', hw, hbd⟩ := hrun c hsym W W hWne hWne hfilt
    have hD := hDstar h0 h1 h2 X' Y' hw
    have hC1le : C1 ≤ C0 := le_max_left _ _
    linarith only [hbd, hD, hC1le]

public theorem compact_mode2_lift.{u} {prof : ℕ} (h1 : 1 ≤ prof) (h4 : prof ≤ 4)
    {c0 c1 v0 v1 J0 J1 u0 u1 u2 f : ℝ}
    (hc : c0 ≤ c1) (hv : v0 ≤ v1)
    (hJ0l : 0 < J0) (hJ0u : J0 ≤ ((m2ParamOfId prof).JStarN : ℝ) / (m2ParamOfId prof).JStarD)
    (hJ1l : 0 < J1) (hJ1u : J1 ≤ ((m2ParamOfId prof).JStarN : ℝ) / (m2ParamOfId prof).JStarD)
    (hf0 : 0 < f)
    (q0 q1 : ℝ → ℝ → ℝ)
    (hq0_cont : Continuous (fun z : ℝ × ℝ => q0 z.1 z.2))
    (hq1_cont : Continuous (fun z : ℝ × ℝ => q1 z.1 z.2))
    (hK_ok : ∀ z ∈ (Set.Icc c0 c1 ×ˢ Set.Icc v0 v1),
      let P := m2ParamOfId prof
      (P.pStarN : ℝ) / P.pStarD < q0 z.1 z.2 ∧ q0 z.1 z.2 < 1 ∧
      (P.pStarN : ℝ) / P.pStarD < q1 z.1 z.2 ∧ q1 z.1 z.2 < 1 ∧
      Real.exp (J1 * divK (q1 z.1 z.2) ((P.thN : ℝ) / P.thD) - J0 * Real.log (q0 z.1 z.2) - u0) +
      Real.exp (J0 * divK (q0 z.1 z.2) ((P.thN : ℝ) / P.thD) - J1 * Real.log (q1 z.1 z.2) - u1) +
      ((P.hN : ℝ) / P.hD) * Real.exp (J0 * divK (q0 z.1 z.2) ((P.tN : ℝ) / P.tD) +
        J1 * divK (q1 z.1 z.2) ((P.tN : ℝ) / P.tD) - u2) < (P.CnetN : ℝ) / P.M) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {α : Type u} [DecidableEq α] (c : α → α → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W X0 : Finset α), 2 ≤ W.card → X0 ⊆ W →
          f * (W.card : ℝ) ≤ (X0.card : ℝ) →
          (∀ v ∈ X0, ∃ z ∈ (Set.Icc c0 c1 ×ˢ Set.Icc v0 v1),
            ((colorNbhd c W 0 v).card : ℝ) = q0 z.1 z.2 * ((W.card : ℝ) - 1) ∧
            ((colorNbhd c W 1 v).card : ℝ) = q1 z.1 z.2 * ((W.card : ℝ) - 1)) →
          ∀ Dstar : ℝ,
            (∀ (h : Fin 3 → ℕ) (X' : Finset α) (Y' : Fin 3 → Finset α),
              MultiWalk c ({0, 1} : Finset (Fin 3)) X0 (fun _ => W) h X' Y' →
              J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
                (u0 * (h 0 : ℝ) + u1 * (h 1 : ℝ) + u2 * (h 2 : ℝ)) ≤ Dstar) →
            (1 + J0 + J1) * Real.log (W.card : ℝ) ≤ Dstar + C0 := by
  open scoped Classical in
  set P := m2ParamOfId prof
  obtain ⟨hne, hhdr, hcov⟩ := m2Prof_certified h1 h4
  have hsound := schur2_cert_sound P (m2StripsOfId prof) hne hhdr hcov
  dsimp only at hsound
  obtain ⟨hth0, hth1, ht0, ht1, _, _, hpS0, _, _, _, _, _, _, _, _, _⟩ := hsound.1
  let K : Set (ℝ × ℝ) := Set.Icc c0 c1 ×ˢ Set.Icc v0 v1
  have hKcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let cost2 : ℝ × ℝ → ℝ := fun pq =>
    Real.exp (J1 * divK pq.2 ((P.thN : ℝ) / P.thD) - J0 * Real.log pq.1 - u0) +
    Real.exp (J0 * divK pq.1 ((P.thN : ℝ) / P.thD) - J1 * Real.log pq.2 - u1) +
    ((P.hN : ℝ) / P.hD) * Real.exp (J0 * divK pq.1 ((P.tN : ℝ) / P.tD) +
      J1 * divK pq.2 ((P.tN : ℝ) / P.tD) - u2)
  have hcont_cost2 : ∀ pq : ℝ × ℝ, 0 < pq.1 → pq.1 < 1 → 0 < pq.2 → pq.2 < 1 → ContinuousAt cost2 pq := by
    intro pq hp0 hp1 hq0 hq1
    have h1 : ContinuousAt (fun x : ℝ × ℝ => divK x.1 ((P.thN : ℝ) / P.thD)) pq :=
      (continuousAt_divK_p hp0 hp1 hth0 hth1).comp continuousAt_fst
    have h2 : ContinuousAt (fun x : ℝ × ℝ => divK x.2 ((P.thN : ℝ) / P.thD)) pq :=
      (continuousAt_divK_p hq0 hq1 hth0 hth1).comp continuousAt_snd
    have h3 : ContinuousAt (fun x : ℝ × ℝ => divK x.1 ((P.tN : ℝ) / P.tD)) pq :=
      (continuousAt_divK_p hp0 hp1 ht0 ht1).comp continuousAt_fst
    have h4' : ContinuousAt (fun x : ℝ × ℝ => divK x.2 ((P.tN : ℝ) / P.tD)) pq :=
      (continuousAt_divK_p hq0 hq1 ht0 ht1).comp continuousAt_snd
    have hl1 : ContinuousAt (fun x : ℝ × ℝ => Real.log x.1) pq :=
      (Real.continuousAt_log (ne_of_gt hp0)).comp continuousAt_fst
    have hl2 : ContinuousAt (fun x : ℝ × ℝ => Real.log x.2) pq :=
      (Real.continuousAt_log (ne_of_gt hq0)).comp continuousAt_snd
    unfold cost2
    exact ((Real.continuous_exp.continuousAt.comp (((continuousAt_const.mul h2).sub (continuousAt_const.mul hl1)).sub continuousAt_const)).add
      (Real.continuous_exp.continuousAt.comp (((continuousAt_const.mul h1).sub (continuousAt_const.mul hl2)).sub continuousAt_const))).add
      (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (((continuousAt_const.mul h3).add (continuousAt_const.mul h4')).sub continuousAt_const)))
  have hex_δ : ∀ z ∈ K, ∃ δ : ℝ, 0 < δ ∧
      (P.pStarN : ℝ) / P.pStarD < q0 z.1 z.2 - 4 * δ ∧ q0 z.1 z.2 - 4 * δ < 1 ∧
      (P.pStarN : ℝ) / P.pStarD < q1 z.1 z.2 - 4 * δ ∧ q1 z.1 z.2 - 4 * δ < 1 ∧
      cost2 (q0 z.1 z.2 - 4 * δ, q1 z.1 z.2 - 4 * δ) < (P.CnetN : ℝ) / P.M := by
    intro z hz
    obtain ⟨h0l, h0u, h1l, h1u, hcost⟩ := hK_ok z hz
    have hcont_t : ContinuousAt (fun d : ℝ => cost2 (q0 z.1 z.2 - 4 * d, q1 z.1 z.2 - 4 * d)) 0 := by
      have hmap : ContinuousAt (fun d : ℝ => (q0 z.1 z.2 - 4 * d, q1 z.1 z.2 - 4 * d)) 0 :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).prodMk
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      have hc := hcont_cost2 (q0 z.1 z.2, q1 z.1 z.2) (lt_trans hpS0 h0l) h0u (lt_trans hpS0 h1l) h1u
      have hc' : ContinuousAt cost2 ((fun d : ℝ => (q0 z.1 z.2 - 4 * d, q1 z.1 z.2 - 4 * d)) 0) := by
        simpa using hc
      exact ContinuousAt.comp (f := fun d : ℝ => (q0 z.1 z.2 - 4 * d, q1 z.1 z.2 - 4 * d)) hc' hmap
    have hev := hcont_t.eventually (gt_mem_nhds (by simpa using hcost))
    obtain ⟨r, hr0, hr_ball⟩ := Metric.mem_nhds_iff.mp hev
    set δ : ℝ := min (r / 2) (min ((q0 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8) ((q1 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8))
    have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by linarith only [h0l]) (by linarith only [h1l]))
    have hδ_r : δ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
      linarith only [min_le_left (r / 2) (min ((q0 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8) ((q1 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8)), hr0]
    refine ⟨δ, hδ0, ?_, by linarith only [h0u, hδ0], ?_, by linarith only [h1u, hδ0], hr_ball hδ_r⟩
    · linarith only [min_le_left ((q0 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8) ((q1 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8),
        min_le_right (r / 2) (min ((q0 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8) ((q1 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8)), h0l]
    · linarith only [min_le_right ((q0 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8) ((q1 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8),
        min_le_right (r / 2) (min ((q0 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8) ((q1 z.1 z.2 - (P.pStarN : ℝ) / P.pStarD) / 8)), h1l]
  let δfn : ℝ × ℝ → ℝ := fun z => if hz : z ∈ K then Classical.choose (hex_δ z hz) else 1
  let U : ℝ × ℝ → Set (ℝ × ℝ) := fun z =>
    {w | q0 z.1 z.2 - δfn z < q0 w.1 w.2 ∧ q1 z.1 z.2 - δfn z < q1 w.1 w.2}
  have hUopen : ∀ z, IsOpen (U z) := fun z =>
    (isOpen_lt continuous_const hq0_cont).inter (isOpen_lt continuous_const hq1_cont)
  have hKcov : K ⊆ ⋃ z ∈ K, U z := fun z hz => by
    refine Set.mem_biUnion hz ?_
    have hδp : 0 < δfn z := by simp only [δfn, dite_eq_left hz]; exact (Classical.choose_spec (hex_δ z hz)).1
    exact ⟨by linarith only [hδp], by linarith only [hδp]⟩
  obtain ⟨tSet, htSetK, htSetFin, htSetCov⟩ := hKcomp.elim_finite_subcover_image (fun z _ => hUopen z) hKcov
  let t : Finset (ℝ × ℝ) := htSetFin.toFinset
  have htK : ∀ {z}, z ∈ t → z ∈ K := fun hz => htSetK (htSetFin.mem_toFinset.mp hz)
  have htcov : K ⊆ ⋃ z ∈ t, U z := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := Set.mem_iUnion₂.mp (htSetCov hz)
    exact Set.mem_iUnion₂.mpr ⟨w, htSetFin.mem_toFinset.mpr hw, hwz⟩
  have hKne : K.Nonempty := ⟨(c0, v0), ⟨le_rfl, hc⟩, ⟨le_rfl, hv⟩⟩
  have htne : t.Nonempty := by
    obtain ⟨z0, hz0⟩ := hKne
    have := htcov hz0
    obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.mp this
    exact ⟨w, hw⟩
  set M : ℕ := t.card
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast htne.card_pos
  have hmw_each : ∀ z ∈ t, ∃ Cz : ℝ, 0 < Cz ∧
      ∀ {α : Type u} [DecidableEq α] (c : α → α → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W Xz : Finset α), W.Nonempty → Xz ⊆ W →
          (f / M) * (W.card : ℝ) ≤ (Xz.card : ℝ) →
          (∀ v ∈ Xz, (q0 z.1 z.2 - 4 * δfn z + 2 * δfn z) * (W.card : ℝ) ≤ ((colorNbhd c W 0 v).card : ℝ) ∧
                     (q1 z.1 z.2 - 4 * δfn z + 2 * δfn z) * (W.card : ℝ) ≤ ((colorNbhd c W 1 v).card : ℝ)) →
          ∀ Dstar : ℝ,
            (∀ (h : Fin 3 → ℕ) (X' : Finset α) (Y' : Fin 3 → Finset α),
              MultiWalk c ({0, 1} : Finset (Fin 3)) Xz (fun _ => W) h X' Y' →
              J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
                (u0 * (h 0 : ℝ) + u1 * (h 1 : ℝ) + u2 * (h 2 : ℝ)) ≤ Dstar) →
            (1 + J0 + J1) * Real.log (W.card : ℝ) ≤ Dstar + Cz := by
    intro z hz
    have hzK : z ∈ K := htK hz
    have hsp := Classical.choose_spec (hex_δ z hzK)
    have hδ_eq : δfn z = Classical.choose (hex_δ z hzK) := dite_eq_left hzK
    rw [hδ_eq]
    exact multi_walk_schur2 P (m2StripsOfId prof) hne hhdr hcov
      hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hJ0l hJ0u hJ1l hJ1u (div_pos hf0 hMpos) hsp.1 hsp.2.2.2.2.2
  let Cfn : ℝ × ℝ → ℝ := fun z => if hz : z ∈ t then Classical.choose (hmw_each z hz) else 1
  set Cmax : ℝ := t.sup' htne Cfn
  have hCmax_pos : 0 < Cmax := by
    obtain ⟨z0, hz0⟩ := htne
    have h1 : 0 < Cfn z0 := by simp only [Cfn, dite_eq_left hz0]; exact (Classical.choose_spec (hmw_each z0 hz0)).1
    exact lt_of_lt_of_le h1 (Finset.le_sup' Cfn hz0)
  set Nmax : ℝ := max 2 (t.sup' htne fun z => 1 / δfn z)
  set C0 : ℝ := max Cmax ((1 + J0 + J1) * Real.log Nmax + 1)
  refine ⟨C0, lt_of_lt_of_le hCmax_pos (le_max_left _ _), fun {α} _ c hsym W X0 hW2 hX0W hX0f hdeg Dstar hDstar => ?_⟩
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hsmall : (W.card : ℝ) ≤ Nmax
  · have hX0ne : X0.Nonempty := Finset.card_pos.mp (by
      have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hWne.card_pos
      have : (0 : ℝ) < (X0.card : ℝ) := lt_of_lt_of_le (mul_pos hf0 hWpos) hX0f
      exact_mod_cast this)
    have hnil := hDstar (fun _ => 0) X0 (fun _ => W) (MultiWalk.nil hX0ne)
    simp only [Nat.cast_zero, mul_zero, add_zero] at hnil
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hWne.card_pos
    have hlogW : Real.log W.card ≤ Real.log Nmax := Real.log_le_log hWpos hsmall
    have hN1 : 0 ≤ Real.log Nmax := Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
    have hC0ge : (1 + J0 + J1) * Real.log Nmax + 1 ≤ C0 := le_max_right _ _
    nlinarith only [hlogW, hnil, hN1, hC0ge, hJ0l, hJ1l]
  · push Not at hsmall
    let Xsub : ℝ × ℝ → Finset α := fun z => X0.filter fun v =>
      (q0 z.1 z.2 - 2 * δfn z) * (W.card : ℝ) ≤ ((colorNbhd c W 0 v).card : ℝ) ∧
      (q1 z.1 z.2 - 2 * δfn z) * (W.card : ℝ) ≤ ((colorNbhd c W 1 v).card : ℝ)
    have hcovX : X0 ⊆ t.biUnion Xsub := by
      intro v hv
      obtain ⟨w, hwK, hdeg0, hdeg1⟩ := hdeg v hv
      obtain ⟨z, hzt, hwUz⟩ := Set.mem_iUnion₂.mp (htcov hwK)
      refine Finset.mem_biUnion.mpr ⟨z, hzt, Finset.mem_filter.mpr ⟨hv, ?_, ?_⟩⟩
      · have hδp : 0 < δfn z := by simp only [δfn, dite_eq_left (htK hzt)]; exact (Classical.choose_spec (hex_δ z (htK hzt))).1
        have hN_gt : 1 / δfn z < (W.card : ℝ) := lt_of_le_of_lt (le_trans (Finset.le_sup' (fun z => 1 / δfn z) hzt) (le_max_right 2 _)) hsmall
        have h1 : 1 < δfn z * (W.card : ℝ) := by have := (div_lt_iff₀ hδp).mp hN_gt; linarith only [this]
        have hqw1 : q0 w.1 w.2 < 1 := (hK_ok w hwK).2.1
        rw [hdeg0]; nlinarith only [hwUz.1, h1, hqw1]
      · have hδp : 0 < δfn z := by simp only [δfn, dite_eq_left (htK hzt)]; exact (Classical.choose_spec (hex_δ z (htK hzt))).1
        have hN_gt : 1 / δfn z < (W.card : ℝ) := lt_of_le_of_lt (le_trans (Finset.le_sup' (fun z => 1 / δfn z) hzt) (le_max_right 2 _)) hsmall
        have h1 : 1 < δfn z * (W.card : ℝ) := by have := (div_lt_iff₀ hδp).mp hN_gt; linarith only [this]
        have hqw1 : q1 w.1 w.2 < 1 := (hK_ok w hwK).2.2.2.1
        rw [hdeg1]; nlinarith only [hwUz.2, h1, hqw1]
    have hsum_card : (X0.card : ℝ) ≤ ∑ z ∈ t, ((Xsub z).card : ℝ) := by
      have h1 : X0.card ≤ (t.biUnion Xsub).card := Finset.card_le_card hcovX
      have h2 : (t.biUnion Xsub).card ≤ ∑ z ∈ t, (Xsub z).card := Finset.card_biUnion_le
      exact_mod_cast le_trans h1 h2
    have hex_z : ∃ z ∈ t, (f / M) * (W.card : ℝ) ≤ ((Xsub z).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ z ∈ t, ((Xsub z).card : ℝ) < ∑ _z ∈ t, (f / M) * (W.card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty htne hall
      have hmul_eq : (t.card : ℝ) * ((f / M) * (W.card : ℝ)) = f * (W.card : ℝ) := by
        have hMt : (t.card : ℝ) = (M : ℝ) := rfl
        rw [hMt]; field_simp [ne_of_gt hMpos]
      rw [Finset.sum_const, nsmul_eq_mul, hmul_eq] at hlt
      linarith only [hX0f, hsum_card, hlt]
    obtain ⟨z, hzt, hXz_card⟩ := hex_z
    have hCz_le : Classical.choose (hmw_each z hzt) ≤ C0 := by
      have h1 : Classical.choose (hmw_each z hzt) = Cfn z := by dsimp only [Cfn]; rw [dite_eq_left hzt]
      rw [h1]; exact le_trans (Finset.le_sup' Cfn hzt) (le_max_left _ _)
    have hXz_sub : Xsub z ⊆ X0 := Finset.filter_subset _ _
    have hbd := (Classical.choose_spec (hmw_each z hzt)).2 c hsym W (Xsub z) hWne (hXz_sub.trans hX0W) hXz_card
      (fun v hv => by
        have hfv := (Finset.mem_filter.mp hv).2
        have heq0 : q0 z.1 z.2 - 4 * δfn z + 2 * δfn z = q0 z.1 z.2 - 2 * δfn z := by ring
        have heq1 : q1 z.1 z.2 - 4 * δfn z + 2 * δfn z = q1 z.1 z.2 - 2 * δfn z := by ring
        rw [heq0, heq1]; exact hfv)
      Dstar
      (fun h X' Y' hw => by
        obtain ⟨X'', _, hw2⟩ := hw.mono_X hXz_sub
        exact hDstar h X'' Y' hw2)
    linarith only [hbd, hCz_le]

public theorem compact_mode3_lift.{u}
    {c0 c1 v0 v1 J0 J1 J2 u0 u1 u2 f : ℝ}
    (hc : c0 ≤ c1) (hv : v0 ≤ v1)
    (hJ0l : 0 < J0) (hJ0u : J0 ≤ 19 / 5)
    (hJ1l : 0 < J1) (hJ1u : J1 ≤ 19 / 5)
    (hJ2l : 0 < J2) (hJ2u : J2 ≤ 19 / 5)
    (hf0 : 0 < f)
    (q0 q1 q2 : ℝ → ℝ → ℝ)
    (hq0_cont : Continuous (fun z : ℝ × ℝ => q0 z.1 z.2))
    (hq1_cont : Continuous (fun z : ℝ × ℝ => q1 z.1 z.2))
    (hq2_cont : Continuous (fun z : ℝ × ℝ => q2 z.1 z.2))
    (hK_ok : ∀ z ∈ (Set.Icc c0 c1 ×ˢ Set.Icc v0 v1),
      (31 / 200 : ℝ) < q0 z.1 z.2 ∧ q0 z.1 z.2 < 1 ∧
      (31 / 200 : ℝ) < q1 z.1 z.2 ∧ q1 z.1 z.2 < 1 ∧
      (31 / 200 : ℝ) < q2 z.1 z.2 ∧ q2 z.1 z.2 < 1 ∧
      Real.exp (J1 * divK (q1 z.1 z.2) (3 / 10) + J2 * divK (q2 z.1 z.2) (3 / 10) - J0 * Real.log (q0 z.1 z.2) - u0) +
      Real.exp (J0 * divK (q0 z.1 z.2) (3 / 10) + J2 * divK (q2 z.1 z.2) (3 / 10) - J1 * Real.log (q1 z.1 z.2) - u1) +
      Real.exp (J0 * divK (q0 z.1 z.2) (3 / 10) + J1 * divK (q1 z.1 z.2) (3 / 10) - J2 * Real.log (q2 z.1 z.2) - u2) <
      (3581 / 5000 : ℝ)) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {α : Type u} [DecidableEq α] (c : α → α → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W X0 : Finset α), 2 ≤ W.card → X0 ⊆ W →
          f * (W.card : ℝ) ≤ (X0.card : ℝ) →
          (∀ v ∈ X0, ∃ z ∈ (Set.Icc c0 c1 ×ˢ Set.Icc v0 v1),
            ((colorNbhd c W 0 v).card : ℝ) = q0 z.1 z.2 * ((W.card : ℝ) - 1) ∧
            ((colorNbhd c W 1 v).card : ℝ) = q1 z.1 z.2 * ((W.card : ℝ) - 1) ∧
            ((colorNbhd c W 2 v).card : ℝ) = q2 z.1 z.2 * ((W.card : ℝ) - 1)) →
          ∀ Dstar : ℝ,
            (∀ (h : Fin 3 → ℕ) (X' : Finset α) (Y' : Fin 3 → Finset α),
              MultiWalk c (Finset.univ : Finset (Fin 3)) X0 (fun _ => W) h X' Y' →
              J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
                J2 * Real.log ((Y' 2).card : ℝ) +
                (u0 * (h 0 : ℝ) + u1 * (h 1 : ℝ) + u2 * (h 2 : ℝ)) ≤ Dstar) →
            (1 + J0 + J1 + J2) * Real.log (W.card : ℝ) ≤ Dstar + C0 := by
  open scoped Classical in
  let K : Set (ℝ × ℝ) := Set.Icc c0 c1 ×ˢ Set.Icc v0 v1
  have hKcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let cost3 : ℝ × ℝ × ℝ → ℝ := fun pqr =>
    Real.exp (J1 * divK pqr.2.1 (3 / 10) + J2 * divK pqr.2.2 (3 / 10) - J0 * Real.log pqr.1 - u0) +
    Real.exp (J0 * divK pqr.1 (3 / 10) + J2 * divK pqr.2.2 (3 / 10) - J1 * Real.log pqr.2.1 - u1) +
    Real.exp (J0 * divK pqr.1 (3 / 10) + J1 * divK pqr.2.1 (3 / 10) - J2 * Real.log pqr.2.2 - u2)
  have hcont_cost3 : ∀ pqr : ℝ × ℝ × ℝ,
      0 < pqr.1 → pqr.1 < 1 → 0 < pqr.2.1 → pqr.2.1 < 1 → 0 < pqr.2.2 → pqr.2.2 < 1 →
      ContinuousAt cost3 pqr := by
    intro pqr h0l h0u h1l h1u h2l h2u
    have hth0 : (0 : ℝ) < 3 / 10 := by norm_num
    have hth1 : (3 / 10 : ℝ) < 1 := by norm_num
    have hproj1 : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.2.1) pqr :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hproj2 : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.2.2) pqr :=
      (continuous_snd.comp continuous_snd).continuousAt
    have hk0 : ContinuousAt (fun x : ℝ × ℝ × ℝ => divK x.1 (3 / 10)) pqr :=
      (continuousAt_divK_p h0l h0u hth0 hth1).comp continuousAt_fst
    have hk1 : ContinuousAt (fun x : ℝ × ℝ × ℝ => divK x.2.1 (3 / 10)) pqr :=
      ContinuousAt.comp (f := fun x : ℝ × ℝ × ℝ => x.2.1) (continuousAt_divK_p h1l h1u hth0 hth1) hproj1
    have hk2 : ContinuousAt (fun x : ℝ × ℝ × ℝ => divK x.2.2 (3 / 10)) pqr :=
      ContinuousAt.comp (f := fun x : ℝ × ℝ × ℝ => x.2.2) (continuousAt_divK_p h2l h2u hth0 hth1) hproj2
    have hl0 : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.log x.1) pqr :=
      (Real.continuousAt_log (ne_of_gt h0l)).comp continuousAt_fst
    have hl1 : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.log x.2.1) pqr :=
      hproj1.log (ne_of_gt h1l)
    have hl2 : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.log x.2.2) pqr :=
      hproj2.log (ne_of_gt h2l)
    unfold cost3
    exact ((Real.continuous_exp.continuousAt.comp ((((continuousAt_const.mul hk1).add (continuousAt_const.mul hk2)).sub (continuousAt_const.mul hl0)).sub continuousAt_const)).add
      (Real.continuous_exp.continuousAt.comp ((((continuousAt_const.mul hk0).add (continuousAt_const.mul hk2)).sub (continuousAt_const.mul hl1)).sub continuousAt_const))).add
      (Real.continuous_exp.continuousAt.comp ((((continuousAt_const.mul hk0).add (continuousAt_const.mul hk1)).sub (continuousAt_const.mul hl2)).sub continuousAt_const))
  have hex_δ : ∀ z ∈ K, ∃ δ : ℝ, 0 < δ ∧
      (31 / 200 : ℝ) < q0 z.1 z.2 - 4 * δ ∧ q0 z.1 z.2 - 4 * δ < 1 ∧
      (31 / 200 : ℝ) < q1 z.1 z.2 - 4 * δ ∧ q1 z.1 z.2 - 4 * δ < 1 ∧
      (31 / 200 : ℝ) < q2 z.1 z.2 - 4 * δ ∧ q2 z.1 z.2 - 4 * δ < 1 ∧
      cost3 (q0 z.1 z.2 - 4 * δ, q1 z.1 z.2 - 4 * δ, q2 z.1 z.2 - 4 * δ) < (3581 / 5000 : ℝ) := by
    intro z hz
    obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u, hcost⟩ := hK_ok z hz
    have hcont_t : ContinuousAt (fun d : ℝ => cost3 (q0 z.1 z.2 - 4 * d, q1 z.1 z.2 - 4 * d, q2 z.1 z.2 - 4 * d)) 0 := by
      have hmap : ContinuousAt (fun d : ℝ => (q0 z.1 z.2 - 4 * d, q1 z.1 z.2 - 4 * d, q2 z.1 z.2 - 4 * d)) 0 :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).prodMk
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).prodMk
            (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
      have hc := hcont_cost3 (q0 z.1 z.2, q1 z.1 z.2, q2 z.1 z.2)
        (lt_trans (by norm_num) h0l) h0u (lt_trans (by norm_num) h1l) h1u (lt_trans (by norm_num) h2l) h2u
      have hc' : ContinuousAt cost3 ((fun d : ℝ => (q0 z.1 z.2 - 4 * d, q1 z.1 z.2 - 4 * d, q2 z.1 z.2 - 4 * d)) 0) := by
        simpa using hc
      exact ContinuousAt.comp (f := fun d : ℝ => (q0 z.1 z.2 - 4 * d, q1 z.1 z.2 - 4 * d, q2 z.1 z.2 - 4 * d)) hc' hmap
    have hev := hcont_t.eventually (gt_mem_nhds (by simpa using hcost))
    obtain ⟨r, hr0, hr_ball⟩ := Metric.mem_nhds_iff.mp hev
    set m1 : ℝ := min ((q0 z.1 z.2 - 31 / 200) / 8) ((q1 z.1 z.2 - 31 / 200) / 8)
    set m2 : ℝ := min m1 ((q2 z.1 z.2 - 31 / 200) / 8)
    set δ : ℝ := min (r / 2) m2
    have hm1 : 0 < m1 := lt_min (by linarith only [h0l]) (by linarith only [h1l])
    have hm2 : 0 < m2 := lt_min hm1 (by linarith only [h2l])
    have hδ0 : 0 < δ := lt_min (by positivity) hm2
    have hδ_r : δ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
      linarith only [min_le_left (r / 2) m2, hr0]
    have hδ_m2 : δ ≤ m2 := min_le_right (r / 2) m2
    have hδ_m1 : δ ≤ m1 := le_trans hδ_m2 (min_le_left m1 _)
    refine ⟨δ, hδ0, ?_, by linarith only [h0u, hδ0], ?_, by linarith only [h1u, hδ0], ?_, by linarith only [h2u, hδ0], hr_ball hδ_r⟩
    · linarith only [hδ_m1, min_le_left ((q0 z.1 z.2 - 31 / 200) / 8) ((q1 z.1 z.2 - 31 / 200) / 8), h0l]
    · linarith only [hδ_m1, min_le_right ((q0 z.1 z.2 - 31 / 200) / 8) ((q1 z.1 z.2 - 31 / 200) / 8), h1l]
    · linarith only [hδ_m2, min_le_right m1 ((q2 z.1 z.2 - 31 / 200) / 8), h2l]
  let δfn : ℝ × ℝ → ℝ := fun z => if hz : z ∈ K then Classical.choose (hex_δ z hz) else 1
  let U : ℝ × ℝ → Set (ℝ × ℝ) := fun z =>
    {w | q0 z.1 z.2 - δfn z < q0 w.1 w.2 ∧ q1 z.1 z.2 - δfn z < q1 w.1 w.2 ∧ q2 z.1 z.2 - δfn z < q2 w.1 w.2}
  have hUopen : ∀ z, IsOpen (U z) := fun z =>
    (isOpen_lt continuous_const hq0_cont).inter ((isOpen_lt continuous_const hq1_cont).inter (isOpen_lt continuous_const hq2_cont))
  have hKcov : K ⊆ ⋃ z ∈ K, U z := fun z hz => by
    refine Set.mem_biUnion hz ?_
    have hδp : 0 < δfn z := by simp only [δfn, dite_eq_left hz]; exact (Classical.choose_spec (hex_δ z hz)).1
    exact ⟨by linarith only [hδp], by linarith only [hδp], by linarith only [hδp]⟩
  obtain ⟨tSet, htSetK, htSetFin, htSetCov⟩ := hKcomp.elim_finite_subcover_image (fun z _ => hUopen z) hKcov
  let t : Finset (ℝ × ℝ) := htSetFin.toFinset
  have htK : ∀ {z}, z ∈ t → z ∈ K := fun hz => htSetK (htSetFin.mem_toFinset.mp hz)
  have htcov : K ⊆ ⋃ z ∈ t, U z := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := Set.mem_iUnion₂.mp (htSetCov hz)
    exact Set.mem_iUnion₂.mpr ⟨w, htSetFin.mem_toFinset.mpr hw, hwz⟩
  have hKne : K.Nonempty := ⟨(c0, v0), ⟨le_rfl, hc⟩, ⟨le_rfl, hv⟩⟩
  have htne : t.Nonempty := by
    obtain ⟨z0, hz0⟩ := hKne
    obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.mp (htcov hz0)
    exact ⟨w, hw⟩
  set M : ℕ := t.card
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast htne.card_pos
  have hmw_each : ∀ z ∈ t, ∃ Cz : ℝ, 0 < Cz ∧
      ∀ {α : Type u} [DecidableEq α] (c : α → α → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W Xz : Finset α), W.Nonempty → Xz ⊆ W →
          (f / M) * (W.card : ℝ) ≤ (Xz.card : ℝ) →
          (∀ v ∈ Xz, (q0 z.1 z.2 - 4 * δfn z + 2 * δfn z) * (W.card : ℝ) ≤ ((colorNbhd c W 0 v).card : ℝ) ∧
                     (q1 z.1 z.2 - 4 * δfn z + 2 * δfn z) * (W.card : ℝ) ≤ ((colorNbhd c W 1 v).card : ℝ) ∧
                     (q2 z.1 z.2 - 4 * δfn z + 2 * δfn z) * (W.card : ℝ) ≤ ((colorNbhd c W 2 v).card : ℝ)) →
          ∀ Dstar : ℝ,
            (∀ (h : Fin 3 → ℕ) (X' : Finset α) (Y' : Fin 3 → Finset α),
              MultiWalk c (Finset.univ : Finset (Fin 3)) Xz (fun _ => W) h X' Y' →
              J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
                J2 * Real.log ((Y' 2).card : ℝ) +
                (u0 * (h 0 : ℝ) + u1 * (h 1 : ℝ) + u2 * (h 2 : ℝ)) ≤ Dstar) →
            (1 + J0 + J1 + J2) * Real.log (W.card : ℝ) ≤ Dstar + Cz := by
    intro z hz
    have hzK : z ∈ K := htK hz
    have hsp := Classical.choose_spec (hex_δ z hzK)
    have hδ_eq : δfn z = Classical.choose (hex_δ z hzK) := dite_eq_left hzK
    rw [hδ_eq]
    exact multi_walk_schur3
      hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1
      hJ0l hJ0u hJ1l hJ1u hJ2l hJ2u (div_pos hf0 hMpos) hsp.1 hsp.2.2.2.2.2.2.2
  let Cfn : ℝ × ℝ → ℝ := fun z => if hz : z ∈ t then Classical.choose (hmw_each z hz) else 1
  set Cmax : ℝ := t.sup' htne Cfn
  have hCmax_pos : 0 < Cmax := by
    obtain ⟨z0, hz0⟩ := htne
    have h1 : 0 < Cfn z0 := by simp only [Cfn, dite_eq_left hz0]; exact (Classical.choose_spec (hmw_each z0 hz0)).1
    exact lt_of_lt_of_le h1 (Finset.le_sup' Cfn hz0)
  set Nmax : ℝ := max 2 (t.sup' htne fun z => 1 / δfn z)
  set C0 : ℝ := max Cmax ((1 + J0 + J1 + J2) * Real.log Nmax + 1)
  refine ⟨C0, lt_of_lt_of_le hCmax_pos (le_max_left _ _), fun {α} _ c hsym W X0 hW2 hX0W hX0f hdeg Dstar hDstar => ?_⟩
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hsmall : (W.card : ℝ) ≤ Nmax
  · have hX0ne : X0.Nonempty := Finset.card_pos.mp (by
      have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hWne.card_pos
      have : (0 : ℝ) < (X0.card : ℝ) := lt_of_lt_of_le (mul_pos hf0 hWpos) hX0f
      exact_mod_cast this)
    have hnil := hDstar (fun _ => 0) X0 (fun _ => W) (MultiWalk.nil hX0ne)
    simp only [Nat.cast_zero, mul_zero, add_zero] at hnil
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hWne.card_pos
    have hlogW : Real.log W.card ≤ Real.log Nmax := Real.log_le_log hWpos hsmall
    have hN1 : 0 ≤ Real.log Nmax := Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
    have hC0ge : (1 + J0 + J1 + J2) * Real.log Nmax + 1 ≤ C0 := le_max_right _ _
    nlinarith only [hlogW, hnil, hN1, hC0ge, hJ0l, hJ1l, hJ2l]
  · push Not at hsmall
    let Xsub : ℝ × ℝ → Finset α := fun z => X0.filter fun v =>
      (q0 z.1 z.2 - 2 * δfn z) * (W.card : ℝ) ≤ ((colorNbhd c W 0 v).card : ℝ) ∧
      (q1 z.1 z.2 - 2 * δfn z) * (W.card : ℝ) ≤ ((colorNbhd c W 1 v).card : ℝ) ∧
      (q2 z.1 z.2 - 2 * δfn z) * (W.card : ℝ) ≤ ((colorNbhd c W 2 v).card : ℝ)
    have hcovX : X0 ⊆ t.biUnion Xsub := by
      intro v hv
      obtain ⟨w, hwK, hdeg0, hdeg1, hdeg2⟩ := hdeg v hv
      obtain ⟨z, hzt, hwUz⟩ := Set.mem_iUnion₂.mp (htcov hwK)
      have hδp : 0 < δfn z := by simp only [δfn, dite_eq_left (htK hzt)]; exact (Classical.choose_spec (hex_δ z (htK hzt))).1
      have hN_gt : 1 / δfn z < (W.card : ℝ) := lt_of_le_of_lt (le_trans (Finset.le_sup' (fun z => 1 / δfn z) hzt) (le_max_right 2 _)) hsmall
      have h1 : 1 < δfn z * (W.card : ℝ) := by have := (div_lt_iff₀ hδp).mp hN_gt; linarith only [this]
      refine Finset.mem_biUnion.mpr ⟨z, hzt, Finset.mem_filter.mpr ⟨hv, ?_, ?_, ?_⟩⟩
      · have hqw1 : q0 w.1 w.2 < 1 := (hK_ok w hwK).2.1
        rw [hdeg0]; nlinarith only [hwUz.1, h1, hqw1]
      · have hqw1 : q1 w.1 w.2 < 1 := (hK_ok w hwK).2.2.2.1
        rw [hdeg1]; nlinarith only [hwUz.2.1, h1, hqw1]
      · have hqw1 : q2 w.1 w.2 < 1 := (hK_ok w hwK).2.2.2.2.2.1
        rw [hdeg2]; nlinarith only [hwUz.2.2, h1, hqw1]
    have hsum_card : (X0.card : ℝ) ≤ ∑ z ∈ t, ((Xsub z).card : ℝ) := by
      have h1 : X0.card ≤ (t.biUnion Xsub).card := Finset.card_le_card hcovX
      have h2 : (t.biUnion Xsub).card ≤ ∑ z ∈ t, (Xsub z).card := Finset.card_biUnion_le
      exact_mod_cast le_trans h1 h2
    have hex_z : ∃ z ∈ t, (f / M) * (W.card : ℝ) ≤ ((Xsub z).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ z ∈ t, ((Xsub z).card : ℝ) < ∑ _z ∈ t, (f / M) * (W.card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty htne hall
      have hmul_eq : (t.card : ℝ) * ((f / M) * (W.card : ℝ)) = f * (W.card : ℝ) := by
        have hMt : (t.card : ℝ) = (M : ℝ) := rfl
        rw [hMt]; field_simp [ne_of_gt hMpos]
      rw [Finset.sum_const, nsmul_eq_mul, hmul_eq] at hlt
      linarith only [hX0f, hsum_card, hlt]
    obtain ⟨z, hzt, hXz_card⟩ := hex_z
    have hCz_le : Classical.choose (hmw_each z hzt) ≤ C0 := by
      have h1 : Classical.choose (hmw_each z hzt) = Cfn z := by dsimp only [Cfn]; rw [dite_eq_left hzt]
      rw [h1]; exact le_trans (Finset.le_sup' Cfn hzt) (le_max_left _ _)
    have hXz_sub : Xsub z ⊆ X0 := Finset.filter_subset _ _
    have hbd := (Classical.choose_spec (hmw_each z hzt)).2 c hsym W (Xsub z) hWne (hXz_sub.trans hX0W) hXz_card
      (fun v hv => by
        have hfv := (Finset.mem_filter.mp hv).2
        have heq0 : q0 z.1 z.2 - 4 * δfn z + 2 * δfn z = q0 z.1 z.2 - 2 * δfn z := by ring
        have heq1 : q1 z.1 z.2 - 4 * δfn z + 2 * δfn z = q1 z.1 z.2 - 2 * δfn z := by ring
        have heq2 : q2 z.1 z.2 - 4 * δfn z + 2 * δfn z = q2 z.1 z.2 - 2 * δfn z := by ring
        rw [heq0, heq1, heq2]; exact hfv)
      Dstar
      (fun h X' Y' hw => by
        obtain ⟨X'', _, hw2⟩ := hw.mono_X hXz_sub
        exact hDstar h X'' Y' hw2)
    linarith only [hbd, hCz_le]


public theorem MultiWalk.step_le_avoid {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} (hsym : ∀ u v, c u v = c v u) {I : Finset (Fin 3)}
    {X X' : Finset α} {Y Y' : Fin 3 → Finset α} {h : Fin 3 → ℕ}
    (hw : MultiWalk c I X Y h X' Y') :
    ∀ (k : Fin 3 → ℕ), Avoids c X k → ∀ a : Fin 3, h a + 2 ≤ k a := by
  induction hw with
  | @nil X Y hX =>
    intro k hAX a
    have := avoids_ge_two hAX hX a
    omega
  | @step X X' Y Y' h v b hv hX1 _ ih =>
    intro k hAX a
    have hAX1 := avoids_colorNbhd hsym hAX hv b
    have hstep := ih (Function.update k b (k b - 1)) hAX1 a
    by_cases hab : a = b
    · subst hab
      simp only [Function.update_self] at hstep ⊢
      omega
    · simp only [Function.update_of_ne hab] at hstep ⊢
      exact hstep

public theorem boot_line_of_check {aN KN LN DN : ℤ}
    (hboot : checkBootDom LN DN = true) (hws : checkWalkSplit aN KN LN = true) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (W : Finset α) (k0 k1 k2 : ℕ), W.Nonempty → Avoids c W ![k0, k1, k2] →
          Real.log W.card ≤ ((DN : ℝ) / DP) * (k0 : ℝ) + ((aN : ℝ) / DP) * (k1 : ℝ) +
            ((KN : ℝ) / DP) * (k2 : ℝ) + C := by
  obtain ⟨hL0, hD0, hL10, hDL10, hdom⟩ := checkBootDom_sound hboot
  obtain ⟨ha0, hK0, _, hsplit⟩ := checkWalkSplit_sound hws
  obtain ⟨C, hCpos, hline⟩ := boot_line_sound bootInit_ok bootRowsAll_ok
  set L : ℝ := (LN : ℝ) / DP
  set D : ℝ := (DN : ℝ) / DP
  set a : ℝ := (aN : ℝ) / DP
  set K : ℝ := (KN : ℝ) / DP
  set l1 : ℝ := Real.exp (L - a)
  set l2 : ℝ := 1 - l1
  have hl1_pos : 0 < l1 := Real.exp_pos _
  have hsum_lt1 : Real.exp (L - a) + Real.exp (L - K) < 1 := by
    have hm := mul_lt_mul_of_pos_left hsplit (Real.exp_pos L)
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have h1 : L + -a = L - a := by ring
    have h2 : L + -K = L - K := by ring
    rwa [h1, h2] at hm
  have hl2_gt : Real.exp (L - K) < l2 := by dsimp [l1, l2]; linarith only [hsum_lt1]
  have hl2_pos : 0 < l2 := lt_trans (Real.exp_pos _) hl2_gt
  have hlsum : l1 + l2 = 1 := by dsimp [l2]; ring
  have hlog1 : L + Real.log (1 / l1) = a := by
    dsimp [l1]; rw [one_div, Real.log_inv, Real.log_exp]; ring
  have hlog2 : L + Real.log (1 / l2) ≤ K := by
    have hlg := Real.log_lt_log (Real.exp_pos (L - K)) hl2_gt
    rw [Real.log_exp] at hlg
    rw [one_div, Real.log_inv]; linarith only [hlg]
  refine ⟨C, hCpos, fun {α} _ c hsym W k0 k1 k2 hW hA => ?_⟩
  have hbd := hline D L hL10 hDL10 hdom c hsym W ![k0, k1, k2] hW hA l1 l2 hl1_pos hl2_pos hlsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hbd
  have hrew : D * (k0 : ℝ) + L * ((k1 : ℝ) + (k2 : ℝ)) +
      (k1 : ℝ) * Real.log (1 / l1) + (k2 : ℝ) * Real.log (1 / l2) =
      D * (k0 : ℝ) + (L + Real.log (1 / l1)) * (k1 : ℝ) + (L + Real.log (1 / l2)) * (k2 : ℝ) := by ring
  rw [hrew, hlog1] at hbd
  have hk2_nn : (0 : ℝ) ≤ (k2 : ℝ) := Nat.cast_nonneg k2
  nlinarith only [hbd, hlog2, hk2_nn]


public structure H2Cell where
  v0N : ℤ
  v1N : ℤ
  vD : ℤ
  mode : ℕ
  prof : ℕ
  J0N : ℤ
  a0N : ℤ
  L0N : ℤ
  K0N : ℤ
  D0N : ℤ
  J1N : ℤ
  a1N : ℤ
  L1N : ℤ
  K1N : ℤ
  D1N : ℤ
  J2N : ℤ
  S2N : ℤ
  A2N : ℤ
  ia2 : ℕ
  ib2 : ℕ
  yN : ℤ
  zN : ℤ
  l1yN : ℤ
  lyN : ℤ
  nlpN : ℤ
  lmzN : ℤ
  lnzN : ℤ
  dkzN : ℤ
  bUbN : ℤ
  lnThN : ℤ
  lnTN : ℤ
  cl00 : CornerLog
  cl01 : CornerLog
  cl10 : CornerLog
  cl11 : CornerLog
  deriving Repr

@[expose] public def checkH2Cell (lines : List (ℤ × ℤ)) (HN TN c0N c1N cD : ℤ) (cell : H2Cell) : Bool :=
  let pD := 2 * cD * cell.vD
  let p0_00 := (cD - c0N) * (2 * cell.vD - cell.v0N)
  let p1_00 := cell.v0N * (cD - c0N)
  let p2_00 := 2 * c0N * cell.vD
  let p0_01 := (cD - c0N) * (2 * cell.vD - cell.v1N)
  let p1_01 := cell.v1N * (cD - c0N)
  let p2_01 := 2 * c0N * cell.vD
  let p0_10 := (cD - c1N) * (2 * cell.vD - cell.v0N)
  let p1_10 := cell.v0N * (cD - c1N)
  let p2_10 := 2 * c1N * cell.vD
  let p0_11 := (cD - c1N) * (2 * cell.vD - cell.v1N)
  let p1_11 := cell.v1N * (cD - c1N)
  let p2_11 := 2 * c1N * cell.vD
  if cell.mode == 1 then
    let RN := HN * DP + cell.J0N * (HN - cell.D0N - cell.a0N)
    let UN := TN * DP + cell.J0N * (TN - cell.K0N)
    (0 < cell.J0N) && (0 < cell.a0N) && (0 < cell.L0N) && (0 < cell.K0N) && (0 < cell.D0N) &&
    (0 < RN) && (0 < UN) &&
    checkBootDom cell.L0N cell.D0N &&
    checkWalkSplit cell.a0N cell.K0N cell.L0N &&
    checkMode1Exact p0_11 pD cell.J0N cell.a0N RN UN
      cell.yN cell.zN cell.l1yN cell.lyN cell.nlpN cell.lmzN cell.lnzN cell.dkzN cell.bUbN
  else if cell.mode == 2 then
    let P := m2ParamOfId cell.prof
    let RN := HN * DP + cell.J0N * (HN - cell.D0N - cell.a0N) + cell.J1N * (HN - cell.D1N - cell.a1N)
    let UN := TN * DP + cell.J0N * (TN - cell.K0N) + cell.J1N * (TN - cell.K1N)
    (1 ≤ cell.prof) && (cell.prof ≤ 4) &&
    (0 < cell.J0N) && (cell.J0N * P.JStarD ≤ P.JStarN * DP) &&
    (0 < cell.a0N) && (0 < cell.L0N) && (0 < cell.K0N) && (0 < cell.D0N) &&
    (0 < cell.J1N) && (cell.J1N * P.JStarD ≤ P.JStarN * DP) &&
    (0 < cell.a1N) && (0 < cell.L1N) && (0 < cell.K1N) && (0 < cell.D1N) &&
    (0 < RN) && (0 < UN) &&
    checkBootDom cell.L0N cell.D0N && checkWalkSplit cell.a0N cell.K0N cell.L0N &&
    checkBootDom cell.L1N cell.D1N && checkWalkSplit cell.a1N cell.K1N cell.L1N &&
    checkMode2Corner cell.prof cell.J0N cell.a0N cell.J1N cell.a1N UN cell.lnThN cell.lnTN p0_00 p1_00 pD cell.cl00 &&
    checkMode2Corner cell.prof cell.J0N cell.a0N cell.J1N cell.a1N UN cell.lnThN cell.lnTN p0_01 p1_01 pD cell.cl01 &&
    checkMode2Corner cell.prof cell.J0N cell.a0N cell.J1N cell.a1N UN cell.lnThN cell.lnTN p0_10 p1_10 pD cell.cl10 &&
    checkMode2Corner cell.prof cell.J0N cell.a0N cell.J1N cell.a1N UN cell.lnThN cell.lnTN p0_11 p1_11 pD cell.cl11
  else if cell.mode == 3 then
    let RN := HN * DP + cell.J0N * (HN - cell.D0N - cell.a0N) + cell.J1N * (HN - cell.D1N - cell.a1N) + cell.J2N * (HN - cell.A2N)
    let UN := TN * DP + cell.J0N * (TN - cell.K0N) + cell.J1N * (TN - cell.K1N) + cell.J2N * (TN - cell.S2N)
    (0 < cell.J0N) && (cell.J0N * 5 ≤ 19 * DP) &&
    (0 < cell.a0N) && (0 < cell.L0N) && (0 < cell.K0N) && (0 < cell.D0N) &&
    (0 < cell.J1N) && (cell.J1N * 5 ≤ 19 * DP) &&
    (0 < cell.a1N) && (0 < cell.L1N) && (0 < cell.K1N) && (0 < cell.D1N) &&
    (0 < cell.J2N) && (cell.J2N * 5 ≤ 19 * DP) && (0 < cell.S2N) &&
    (0 < RN) && (0 < UN) &&
    checkBootDom cell.L0N cell.D0N && checkWalkSplit cell.a0N cell.K0N cell.L0N &&
    checkBootDom cell.L1N cell.D1N && checkWalkSplit cell.a1N cell.K1N cell.L1N &&
    checkH2Line lines cell.S2N cell.A2N cell.ia2 cell.ib2 &&
    checkMode3Corner cell.J0N cell.a0N cell.J1N cell.a1N cell.J2N cell.S2N cell.lnThN p0_00 p1_00 p2_00 pD cell.cl00 &&
    checkMode3Corner cell.J0N cell.a0N cell.J1N cell.a1N cell.J2N cell.S2N cell.lnThN p0_01 p1_01 p2_01 pD cell.cl01 &&
    checkMode3Corner cell.J0N cell.a0N cell.J1N cell.a1N cell.J2N cell.S2N cell.lnThN p0_10 p1_10 p2_10 pD cell.cl10 &&
    checkMode3Corner cell.J0N cell.a0N cell.J1N cell.a1N cell.J2N cell.S2N cell.lnThN p0_11 p1_11 p2_11 pD cell.cl11
  else false

@[expose] public def checkH2CellChunk (lines : List (ℤ × ℤ)) (HN TN c0N c1N cD : ℤ)
    (curN curD endN endD : ℤ) : List H2Cell → Bool
  | [] => decide (curN * endD = endN * curD)
  | cell :: rest =>
      (0 < cell.vD) && (0 ≤ cell.v0N) && (cell.v0N < cell.v1N) && (cell.v1N ≤ cell.vD) &&
      (cell.v0N * curD == curN * cell.vD) &&
      checkH2Cell lines HN TN c0N c1N cD cell &&
      checkH2CellChunk lines HN TN c0N c1N cD cell.v1N cell.vD endN endD rest

public theorem checkH2CellChunk_append {lines : List (ℤ × ℤ)} {HN TN c0N c1N cD curN curD midN midD endN endD : ℤ}
    (hmidD : 0 < midD) {xs ys : List H2Cell}
    (hx : checkH2CellChunk lines HN TN c0N c1N cD curN curD midN midD xs = true)
    (hy : checkH2CellChunk lines HN TN c0N c1N cD midN midD endN endD ys = true) :
    checkH2CellChunk lines HN TN c0N c1N cD curN curD endN endD (xs ++ ys) = true := by
  induction xs generalizing curN curD with
  | nil =>
    simp only [checkH2CellChunk, decide_eq_true_eq] at hx
    cases ys with
    | nil =>
      simp only [List.nil_append, checkH2CellChunk, decide_eq_true_eq] at hy ⊢
      have h1 : (curN * endD) * midD = (endN * curD) * midD :=
        calc (curN * endD) * midD = (curN * midD) * endD := by ring
        _ = (midN * curD) * endD := by rw [hx]
        _ = (midN * endD) * curD := by ring
        _ = (endN * midD) * curD := by rw [hy]
        _ = (endN * curD) * midD := by ring
      exact mul_right_cancel₀ (ne_of_gt hmidD) h1
    | cons cell rest =>
      simp only [List.nil_append, checkH2CellChunk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy ⊢
      refine ⟨⟨⟨⟨⟨⟨hy.1.1.1.1.1.1, hy.1.1.1.1.1.2⟩, hy.1.1.1.1.2⟩, hy.1.1.1.2⟩, ?_⟩, hy.1.2⟩, hy.2⟩
      have h1 : (cell.v0N * curD) * midD = (curN * cell.vD) * midD :=
        calc (cell.v0N * curD) * midD = (cell.v0N * midD) * curD := by ring
        _ = (midN * cell.vD) * curD := by rw [hy.1.1.2]
        _ = (midN * curD) * cell.vD := by ring
        _ = (curN * midD) * cell.vD := by rw [← hx]
        _ = (curN * cell.vD) * midD := by ring
      exact mul_right_cancel₀ (ne_of_gt hmidD) h1
  | cons cell rest ih =>
    simp only [List.cons_append, checkH2CellChunk, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

public structure H2Strip where
  c0N : ℤ
  c1N : ℤ
  cD : ℤ
  cells : List H2Cell
  deriving Repr

@[expose] public def checkH2StageHeader (lines : List (ℤ × ℤ)) (SN AN TN HN s3N : ℤ)
    (joinIdx : Option ℕ) : Bool :=
  let eS := expLB SN DP 12 DEXP_S
  (0 < TN) && (TN ≤ SN) && (0 < HN) && (0 < AN) && (0 < s3N) && (s3N < DP) &&
  (0 < eS) && (DP * DEXP_S < s3N * eS) &&
  match joinIdx with
  | none => (TN == SN) && (AN == HN)
  | some j =>
    match lines[j]? with
    | none => false
    | some (S0N, A0N) =>
      (0 < A0N) && (TN < SN) && (SN < S0N) &&
      (A0N * (SN - TN) + HN * (S0N - SN) ≤ AN * (S0N - TN))

private def SparseRegionBound (H T : ℝ) (R : Set (ℝ × ℝ)) : Prop :=
  ∀ f : ℝ, 0 < f → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ u v, c u v = c v u) →
      ∀ (W X0 : Finset (Fin N)) (k k2 : ℕ), 2 ≤ W.card → X0 ⊆ W → Avoids c W ![k, k, k2] →
        f * (W.card : ℝ) ≤ (X0.card : ℝ) →
        (∀ v ∈ X0, ∃ z ∈ R,
          ((colorNbhd c W 0 v).card : ℝ) = ((1 - z.1) * (2 - z.2) / 2) * ((W.card : ℝ) - 1) ∧
          ((colorNbhd c W 1 v).card : ℝ) = (z.2 * (1 - z.1) / 2) * ((W.card : ℝ) - 1) ∧
          ((colorNbhd c W 2 v).card : ℝ) = z.1 * ((W.card : ℝ) - 1)) →
        Real.log W.card ≤ H * (k : ℝ) + T * (k2 : ℝ) + C

private lemma SparseRegionBound.union {H T : ℝ} {R1 R2 : Set (ℝ × ℝ)}
    (h1 : SparseRegionBound H T R1) (h2 : SparseRegionBound H T R2) :
    SparseRegionBound H T (R1 ∪ R2) := by
  open scoped Classical in
  intro f hf
  obtain ⟨C1, hC1, hr1⟩ := h1 (f / 2) (half_pos hf)
  obtain ⟨C2, hC2, hr2⟩ := h2 (f / 2) (half_pos hf)
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), fun N c hsym W X0 k k2 hW2 hX0W hA hX0f hin => ?_⟩
  let X1 : Finset (Fin N) := X0.filter fun v => ∃ z ∈ R1,
    ((colorNbhd c W 0 v).card : ℝ) = ((1 - z.1) * (2 - z.2) / 2) * ((W.card : ℝ) - 1) ∧
    ((colorNbhd c W 1 v).card : ℝ) = (z.2 * (1 - z.1) / 2) * ((W.card : ℝ) - 1) ∧
    ((colorNbhd c W 2 v).card : ℝ) = z.1 * ((W.card : ℝ) - 1)
  let X2 : Finset (Fin N) := X0.filter fun v => ∃ z ∈ R2,
    ((colorNbhd c W 0 v).card : ℝ) = ((1 - z.1) * (2 - z.2) / 2) * ((W.card : ℝ) - 1) ∧
    ((colorNbhd c W 1 v).card : ℝ) = (z.2 * (1 - z.1) / 2) * ((W.card : ℝ) - 1) ∧
    ((colorNbhd c W 2 v).card : ℝ) = z.1 * ((W.card : ℝ) - 1)
  have hcov : X0 ⊆ X1 ∪ X2 := by
    intro v hv
    obtain ⟨z, hz, hd⟩ := hin v hv
    rw [Finset.mem_union]
    rcases hz with hz1 | hz2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv, z, hz1, hd⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hv, z, hz2, hd⟩)
  have hcard : (X0.card : ℝ) ≤ (X1.card : ℝ) + (X2.card : ℝ) := by
    have hle : X0.card ≤ X1.card + X2.card := le_trans (Finset.card_le_card hcov) (Finset.card_union_le X1 X2)
    exact_mod_cast hle
  by_cases h1big : (f / 2) * (W.card : ℝ) ≤ (X1.card : ℝ)
  · have hbd := hr1 N c hsym W X1 k k2 hW2 ((Finset.filter_subset _ _).trans hX0W) hA h1big
      (fun v hv => (Finset.mem_filter.mp hv).2)
    linarith only [hbd, le_max_left C1 C2]
  · have h2big : (f / 2) * (W.card : ℝ) ≤ (X2.card : ℝ) := by linarith only [hX0f, hcard, h1big]
    have hbd := hr2 N c hsym W X2 k k2 hW2 ((Finset.filter_subset _ _).trans hX0W) hA h2big
      (fun v hv => (Finset.mem_filter.mp hv).2)
    linarith only [hbd, le_max_right C1 C2]

private lemma checkH2Cell_sound {lines : List (ℤ × ℤ)} {HN TN c0N c1N cD : ℤ} {cell : H2Cell}
    (hprev : ∀ i (hi : i < lines.length), H2Bound ((lines[i]).1 / DP) ((lines[i]).2 / DP))
    (hcD : 0 < cD) (_hc0 : 0 ≤ c0N) (hc01 : c0N < c1N) (hc1 : c1N < cD)
    (hvD : 0 < cell.vD) (_hv0 : 0 ≤ cell.v0N) (hv01 : cell.v0N < cell.v1N) (hv1 : cell.v1N ≤ cell.vD)
    (hchk : checkH2Cell lines HN TN c0N c1N cD cell = true) :
    SparseRegionBound ((HN : ℝ) / DP) ((TN : ℝ) / DP)
      (Set.Icc ((c0N : ℝ) / cD) ((c1N : ℝ) / cD) ×ˢ Set.Icc ((cell.v0N : ℝ) / cell.vD) ((cell.v1N : ℝ) / cell.vD)) := by
  have hDPR : (0 : ℝ) < DP := by unfold DP; norm_num
  have hDP2R : (0 : ℝ) < DP2 := by unfold DP2; norm_num
  have hcDR : (0 : ℝ) < cD := by exact_mod_cast hcD
  have hvDR : (0 : ℝ) < cell.vD := by exact_mod_cast hvD
  set H : ℝ := (HN : ℝ) / DP
  set T : ℝ := (TN : ℝ) / DP
  set c0 : ℝ := (c0N : ℝ) / cD
  set c1 : ℝ := (c1N : ℝ) / cD
  set v0 : ℝ := (cell.v0N : ℝ) / cell.vD
  set v1 : ℝ := (cell.v1N : ℝ) / cell.vD
  have hc01R : c0 ≤ c1 := div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hc01) (le_of_lt hcDR)
  have hv01R : v0 ≤ v1 := div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hv01) (le_of_lt hvDR)
  have hc1_lt1 : c1 < 1 := (div_lt_one hcDR).mpr (by exact_mod_cast hc1)
  have hv1_le1 : v1 ≤ 1 := (div_le_one hvDR).mpr (by exact_mod_cast hv1)
  set q0 : ℝ → ℝ → ℝ := fun c v => (1 - c) * (2 - v) / 2
  set q1 : ℝ → ℝ → ℝ := fun c v => v * (1 - c) / 2
  set q2 : ℝ → ℝ → ℝ := fun c _ => c
  have hcorner_eq : ∀ (cn vn : ℤ),
      q0 ((cn : ℝ) / cD) ((vn : ℝ) / cell.vD) = (((cD - cn) * (2 * cell.vD - vn) : ℤ) : ℝ) / ((2 * cD * cell.vD : ℤ) : ℝ) ∧
      q1 ((cn : ℝ) / cD) ((vn : ℝ) / cell.vD) = ((vn * (cD - cn) : ℤ) : ℝ) / ((2 * cD * cell.vD : ℤ) : ℝ) ∧
      q2 ((cn : ℝ) / cD) ((vn : ℝ) / cell.vD) = ((2 * cn * cell.vD : ℤ) : ℝ) / ((2 * cD * cell.vD : ℤ) : ℝ) := by
    intro cn vn
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [q0, q1, q2] <;> push_cast <;> field_simp [ne_of_gt hcDR, ne_of_gt hvDR]
  unfold checkH2Cell at hchk
  by_cases hm1 : cell.mode = 1
  · simp only [hm1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hJ0, ha0⟩, hL0⟩, hK0⟩, hD0⟩, hRN⟩, hUN⟩, hboot0⟩, hws0⟩, hm1ok⟩
    obtain ⟨hpmin0, hpmin1, hJ0R, ha0R, hRR, hUR, hy0, hy1, hz0, hz1, ho1a, ho1b⟩ := checkMode1Exact_sound hm1ok
    obtain ⟨Cb, hCb, hboot_run⟩ := boot_line_of_check hboot0 hws0
    set J0 : ℝ := (cell.J0N : ℝ) / DP
    set a0 : ℝ := (cell.a0N : ℝ) / DP
    set K0 : ℝ := (cell.K0N : ℝ) / DP
    set D0 : ℝ := (cell.D0N : ℝ) / DP
    set R : ℝ := ((HN * DP + cell.J0N * (HN - cell.D0N - cell.a0N) : ℤ) : ℝ) / DP2
    set U : ℝ := ((TN * DP + cell.J0N * (TN - cell.K0N) : ℤ) : ℝ) / DP2
    have hR_eq : R = H + J0 * (H - D0 - a0) := by
      dsimp [R, H, J0, D0, a0]; push_cast; unfold DP2 DP; ring
    have hU_eq : U = T + J0 * (T - K0) := by
      dsimp [U, T, J0, K0]; push_cast; unfold DP2 DP; ring
    intro f hf
    obtain ⟨C1, hC1, hrun⟩ := compact_mode1_lift hpmin0 hpmin1 hy0 hy1 hz0 hz1 hJ0R hf ho1a ho1b
    set Ctot : ℝ := (J0 * Cb + C1) / (1 + J0)
    have hCtot_pos : 0 < Ctot := div_pos (by nlinarith only [hJ0R, hCb, hC1]) (by linarith only [hJ0R])
    refine ⟨Ctot, hCtot_pos, fun N c hsym W X0 k k2 hW2 hX0W hA hX0f hin => ?_⟩
    have hdeg_min : ∀ v ∈ X0,
        (((cD - c1N) * (2 * cell.vD - cell.v1N) : ℤ) : ℝ) / ((2 * cD * cell.vD : ℤ) : ℝ) * ((W.card : ℝ) - 1) ≤
          ((colorNbhd c W 0 v).card : ℝ) := by
      intro v hv
      obtain ⟨z, hz, hd0, _, _⟩ := hin v hv
      rw [hd0, ← (hcorner_eq c1N cell.v1N).1]
      have h1z : 0 ≤ 1 - z.1 := by linarith only [hz.1.2, hc1_lt1]
      have h2z : 0 ≤ 2 - z.2 := by linarith only [hz.2.2, hv1_le1]
      have h1c : 0 ≤ 1 - c1 := by linarith only [hc1_lt1]
      have h2v : 0 ≤ 2 - v1 := by linarith only [hv1_le1]
      have hqle : q0 c1 v1 ≤ q0 z.1 z.2 := by
        dsimp [q0]; nlinarith only [hz.1.2, hz.2.2, h1z, h2z, h1c, h2v]
      have hW1 : (0 : ℝ) ≤ (W.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW2
        linarith only [this]
      exact mul_le_mul_of_nonneg_right hqle hW1
    have hDstar : ∀ (h0 h1 h2 : ℕ) (X' Y' : Finset (Fin N)),
        OneWalk c W W h0 h1 h2 X' Y' →
        J0 * a0 * h0 + R * h1 + U * h2 + J0 * Real.log (Y'.card : ℝ) ≤
          (1 + J0) * (H * (k : ℝ) + T * (k2 : ℝ)) + J0 * Cb := by
      intro h0 h1 h2 X' Y' hw
      obtain ⟨_, _, hY'ne, _, hh0, hh1, hh2, hAY'⟩ :=
        OneWalk.avoids_terminal hsym hw (Finset.Subset.refl W) hA
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hh0 hh1 hh2 hAY'
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have hA_rec : Avoids (fun u v => σ (c u v)) Y' ![k, k - h0, k2] := by
        have hr := hAY'.recolor σ
        have hkeq : (fun i : Fin 3 => (![k - h0, k, k2] : Fin 3 → ℕ) (σ.symm i)) = ![k, k - h0, k2] :=
          fin3_eq_of_012 (by rw [show σ.symm 0 = 1 by decide]; rfl)
            (by rw [show σ.symm 1 = 0 by decide]; rfl)
            (by rw [show σ.symm 2 = 2 by decide]; rfl)
        rwa [hkeq] at hr
      have hsym_rec : ∀ u v, σ (c u v) = σ (c v u) := fun u v => congrArg σ (hsym u v)
      have hYbd := hboot_run (fun u v => σ (c u v)) hsym_rec Y' k (k - h0) k2 hY'ne hA_rec
      have hk_sub : ((k - h0 : ℕ) : ℝ) = (k : ℝ) - (h0 : ℝ) := by rw [Nat.cast_sub (by omega : h0 ≤ k)]
      rw [hk_sub] at hYbd
      have hh1R : (h1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : h1 ≤ k)
      have hh2R : (h2 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast (by omega : h2 ≤ k2)
      have hmulY := mul_le_mul_of_nonneg_left hYbd (le_of_lt hJ0R)
      nlinarith only [hmulY, hh1R, hh2R, hRR, hUR, hR_eq, hU_eq]
    have hmain := hrun c hsym W X0 hW2 hX0W hX0f hdeg_min ((1 + J0) * (H * (k : ℝ) + T * (k2 : ℝ)) + J0 * Cb) hDstar
    have hden : 0 < 1 + J0 := by linarith only [hJ0R]
    have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hden)
    have hlhs : (1 + J0) * Real.log (W.card : ℝ) / (1 + J0) = Real.log (W.card : ℝ) := by
      field_simp [ne_of_gt hden]
    have hrhs : ((1 + J0) * (H * (k : ℝ) + T * (k2 : ℝ)) + J0 * Cb + C1) / (1 + J0) =
        H * (k : ℝ) + T * (k2 : ℝ) + Ctot := by
      dsimp [Ctot]; field_simp [ne_of_gt hden]; ring
    linarith only [hdiv, hlhs, hrhs]
  · have hm1f : (cell.mode == 1) = false := beq_false_of_ne hm1
    simp only [hm1f, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hm2 : cell.mode = 2
    · simp only [hm2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1, hp4⟩, hJ0⟩, hJ0u⟩, ha0⟩, hL0⟩, hK0⟩, hD0⟩, hJ1⟩, hJ1u⟩, ha1⟩, hL1⟩, hK1⟩, hD1⟩, hRN⟩, hUN⟩, hboot0⟩, hws0⟩, hboot1⟩, hws1⟩, hk00⟩, hk01⟩, hk10⟩, hk11⟩
      set P := m2ParamOfId cell.prof
      set J0 : ℝ := (cell.J0N : ℝ) / DP
      set a0 : ℝ := (cell.a0N : ℝ) / DP
      set K0 : ℝ := (cell.K0N : ℝ) / DP
      set D0 : ℝ := (cell.D0N : ℝ) / DP
      set J1 : ℝ := (cell.J1N : ℝ) / DP
      set a1 : ℝ := (cell.a1N : ℝ) / DP
      set K1 : ℝ := (cell.K1N : ℝ) / DP
      set D1 : ℝ := (cell.D1N : ℝ) / DP
      set R : ℝ := ((HN * DP + cell.J0N * (HN - cell.D0N - cell.a0N) + cell.J1N * (HN - cell.D1N - cell.a1N) : ℤ) : ℝ) / DP2
      set U : ℝ := ((TN * DP + cell.J0N * (TN - cell.K0N) + cell.J1N * (TN - cell.K1N) : ℤ) : ℝ) / DP2
      have hJ0R : 0 < J0 := div_pos (by exact_mod_cast hJ0) hDPR
      have hJ1R : 0 < J1 := div_pos (by exact_mod_cast hJ1) hDPR
      have hRR : 0 < R := div_pos (by exact_mod_cast hRN) hDP2R
      have hUR : 0 < U := div_pos (by exact_mod_cast hUN) hDP2R
      have hJSD : (0 : ℝ) < P.JStarD := by
        dsimp [P]
        interval_cases cell.prof <;> (dsimp [m2ParamOfId, schur2Param1, schur2Param2, schur2Param3, schur2Param4]; norm_num)
      have hJ0uR : J0 ≤ (P.JStarN : ℝ) / P.JStarD := by
        dsimp [J0]; rw [div_le_div_iff₀ hDPR hJSD]; exact_mod_cast hJ0u
      have hJ1uR : J1 ≤ (P.JStarN : ℝ) / P.JStarD := by
        dsimp [J1]; rw [div_le_div_iff₀ hDPR hJSD]; exact_mod_cast hJ1u
      have hR_eq : R = H + J0 * (H - D0 - a0) + J1 * (H - D1 - a1) := by
        dsimp [R, H, J0, D0, a0, J1, D1, a1]; push_cast; unfold DP2 DP; ring
      have hU_eq : U = T + J0 * (T - K0) + J1 * (T - K1) := by
        dsimp [U, T, J0, K0, J1, K1]; push_cast; unfold DP2 DP; ring
      obtain ⟨Cb0, hCb0, hboot_run0⟩ := boot_line_of_check hboot0 hws0
      obtain ⟨Cb1, hCb1, hboot_run1⟩ := boot_line_of_check hboot1 hws1
      have hsc00 := checkMode2Corner_sound hJ0 hJ1 hk00
      have hsc01 := checkMode2Corner_sound hJ0 hJ1 hk01
      have hsc10 := checkMode2Corner_sound hJ0 hJ1 hk10
      have hsc11 := checkMode2Corner_sound hJ0 hJ1 hk11
      obtain ⟨hne, hhdr, hcov⟩ := m2Prof_certified hp1 hp4
      have hsound := schur2_cert_sound P (m2StripsOfId cell.prof) hne hhdr hcov
      dsimp only at hsound
      obtain ⟨hth0, hth1, ht0, ht1, hh0, _, hpS0, _, _, _, _, _, _, _, _, _⟩ := hsound.1
      have hK_ok : ∀ z ∈ (Set.Icc c0 c1 ×ˢ Set.Icc v0 v1),
          (P.pStarN : ℝ) / P.pStarD < q0 z.1 z.2 ∧ q0 z.1 z.2 < 1 ∧
          (P.pStarN : ℝ) / P.pStarD < q1 z.1 z.2 ∧ q1 z.1 z.2 < 1 ∧
          Real.exp (J1 * divK (q1 z.1 z.2) ((P.thN : ℝ) / P.thD) - J0 * Real.log (q0 z.1 z.2) - J0 * a0) +
          Real.exp (J0 * divK (q0 z.1 z.2) ((P.thN : ℝ) / P.thD) - J1 * Real.log (q1 z.1 z.2) - J1 * a1) +
          ((P.hN : ℝ) / P.hD) * Real.exp (J0 * divK (q0 z.1 z.2) ((P.tN : ℝ) / P.tD) +
            J1 * divK (q1 z.1 z.2) ((P.tN : ℝ) / P.tD) - U) < (P.CnetN : ℝ) / P.M := by
        intro z hz
        have hlt_c : c0 < c1 := div_lt_div_of_pos_right (show (c0N : ℝ) < (c1N : ℝ) by exact_mod_cast hc01) hcDR
        have hlt_v : v0 < v1 := div_lt_div_of_pos_right (show (cell.v0N : ℝ) < (cell.v1N : ℝ) by exact_mod_cast hv01) hvDR
        obtain ⟨w00, w01, w10, w11, hw00, hw01, hw10, hw11, hwsum, hbil⟩ :=
          rect_bilinear_weights hlt_c hlt_v hz.1.1 hz.1.2 hz.2.1 hz.2.2
        have hq0_comb : q0 z.1 z.2 = w00 * q0 c0 v0 + w01 * q0 c0 v1 + w10 * q0 c1 v0 + w11 * q0 c1 v1 := by
          have := hbil 1 (-1) (-1 / 2) (1 / 2)
          have hrew : ∀ c v : ℝ, (1 : ℝ) + (-1) * c + (-1 / 2) * v + (1 / 2) * (c * v) = q0 c v := fun c v => by dsimp [q0]; ring
          rw [hrew, hrew, hrew, hrew, hrew] at this; exact this
        have hq1_comb : q1 z.1 z.2 = w00 * q1 c0 v0 + w01 * q1 c0 v1 + w10 * q1 c1 v0 + w11 * q1 c1 v1 := by
          have := hbil 0 0 (1 / 2) (-1 / 2)
          have hrew : ∀ c v : ℝ, (0 : ℝ) + 0 * c + (1 / 2) * v + (-1 / 2) * (c * v) = q1 c v := fun c v => by dsimp [q1]; ring
          rw [hrew, hrew, hrew, hrew, hrew] at this; exact this
        rw [← (hcorner_eq c0N cell.v0N).1, ← (hcorner_eq c0N cell.v0N).2.1] at hsc00
        rw [← (hcorner_eq c0N cell.v1N).1, ← (hcorner_eq c0N cell.v1N).2.1] at hsc01
        rw [← (hcorner_eq c1N cell.v0N).1, ← (hcorner_eq c1N cell.v0N).2.1] at hsc10
        rw [← (hcorner_eq c1N cell.v1N).1, ← (hcorner_eq c1N cell.v1N).2.1] at hsc11
        have hp0l : (P.pStarN : ℝ) / P.pStarD < q0 z.1 z.2 := by
          rw [hq0_comb]; exact convex4_gt hw00 hw01 hw10 hw11 hwsum hsc00.2.2.1 hsc01.2.2.1 hsc10.2.2.1 hsc11.2.2.1
        have hp0u : q0 z.1 z.2 < 1 := by
          rw [hq0_comb]; exact convex4_lt hw00 hw01 hw10 hw11 hwsum hsc00.2.2.2.1 hsc01.2.2.2.1 hsc10.2.2.2.1 hsc11.2.2.2.1
        have hp1l : (P.pStarN : ℝ) / P.pStarD < q1 z.1 z.2 := by
          rw [hq1_comb]; exact convex4_gt hw00 hw01 hw10 hw11 hwsum hsc00.2.2.2.2.1 hsc01.2.2.2.2.1 hsc10.2.2.2.2.1 hsc11.2.2.2.2.1
        have hp1u : q1 z.1 z.2 < 1 := by
          rw [hq1_comb]; exact convex4_lt hw00 hw01 hw10 hw11 hwsum hsc00.2.2.2.2.2.1 hsc01.2.2.2.2.2.1 hsc10.2.2.2.2.2.1 hsc11.2.2.2.2.2.1
        refine ⟨hp0l, hp0u, hp1l, hp1u, ?_⟩
        let F2 : (Fin 3 → ℝ) → ℝ := fun q =>
          Real.exp (J1 * divK (q 1) ((P.thN : ℝ) / P.thD) - J0 * Real.log (q 0) - J0 * a0) +
          Real.exp (J0 * divK (q 0) ((P.thN : ℝ) / P.thD) - J1 * Real.log (q 1) - J1 * a1) +
          ((P.hN : ℝ) / P.hD) * Real.exp (J0 * divK (q 0) ((P.tN : ℝ) / P.tD) +
            J1 * divK (q 1) ((P.tN : ℝ) / P.tD) - U)
        have hconv2 := mode2_cost_convex (u0 := J0 * a0) (u1 := J1 * a1) (u2 := U) hth0 hth1 ht0 ht1 hh0 hJ0R hJ1R
        have hF_lt := convex_four_corners_le (F := F2)
          (q00 := ![q0 c0 v0, q1 c0 v0, 1 / 2]) (q01 := ![q0 c0 v1, q1 c0 v1, 1 / 2])
          (q10 := ![q0 c1 v0, q1 c1 v0, 1 / 2]) (q11 := ![q0 c1 v1, q1 c1 v1, 1 / 2])
          hw00 hw01 hw10 hw11 hwsum hconv2
          (fin3_in_Ioo (lt_trans hpS0 hsc00.2.2.1) hsc00.2.2.2.1 (lt_trans hpS0 hsc00.2.2.2.2.1) hsc00.2.2.2.2.2.1 (by norm_num) (by norm_num))
          (fin3_in_Ioo (lt_trans hpS0 hsc01.2.2.1) hsc01.2.2.2.1 (lt_trans hpS0 hsc01.2.2.2.2.1) hsc01.2.2.2.2.2.1 (by norm_num) (by norm_num))
          (fin3_in_Ioo (lt_trans hpS0 hsc10.2.2.1) hsc10.2.2.2.1 (lt_trans hpS0 hsc10.2.2.2.2.1) hsc10.2.2.2.2.2.1 (by norm_num) (by norm_num))
          (fin3_in_Ioo (lt_trans hpS0 hsc11.2.2.1) hsc11.2.2.2.1 (lt_trans hpS0 hsc11.2.2.2.2.1) hsc11.2.2.2.2.2.1 (by norm_num) (by norm_num))
          hsc00.2.2.2.2.2.2 hsc01.2.2.2.2.2.2 hsc10.2.2.2.2.2.2 hsc11.2.2.2.2.2.2
        simpa [F2, hq0_comb, hq1_comb, Matrix.tail_cons] using hF_lt
      intro f hf
      have hq0c : Continuous (fun z : ℝ × ℝ => q0 z.1 z.2) := by dsimp [q0]; fun_prop
      have hq1c : Continuous (fun z : ℝ × ℝ => q1 z.1 z.2) := by dsimp [q1]; fun_prop
      obtain ⟨C1, hC1, hrun⟩ := compact_mode2_lift hp1 hp4 hc01R hv01R hJ0R hJ0uR hJ1R hJ1uR hf q0 q1 hq0c hq1c hK_ok
      set Ctot : ℝ := (J0 * Cb0 + J1 * Cb1 + C1) / (1 + J0 + J1)
      have hCtot_pos : 0 < Ctot := div_pos (by nlinarith only [hJ0R, hCb0, hJ1R, hCb1, hC1]) (by linarith only [hJ0R, hJ1R])
      refine ⟨Ctot, hCtot_pos, fun N c hsym W X0 k k2 hW2 hX0W hA hX0f hin => ?_⟩
      have hDstar : ∀ (h : Fin 3 → ℕ) (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)),
          MultiWalk c ({0, 1} : Finset (Fin 3)) X0 (fun _ => W) h X' Y' →
          J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
            (J0 * a0 * (h 0 : ℝ) + J1 * a1 * (h 1 : ℝ) + U * (h 2 : ℝ)) ≤
            (1 + J0 + J1) * (H * (k : ℝ) + T * (k2 : ℝ)) + (J0 * Cb0 + J1 * Cb1) := by
        intro h X' Y' hw
        have hinv := hw.invariants (fun _ _ => hX0W)
        have hA0_raw := hw.avoids_terminal hsym (fun _ _ => hX0W) (by simp : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hA
        have hA1_raw := hw.avoids_terminal hsym (fun _ _ => hX0W) (by simp : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hA
        have hstep2 := hw.step_le_avoid hsym ![k, k, k2] (fun col S hS hcard => hA col S (hS.trans hX0W) hcard) 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hA0_raw hA1_raw hstep2
        have hY0ne : (Y' 0).Nonempty := (hinv.2.2.1 0 (by simp)).2.2
        have hY1ne : (Y' 1).Nonempty := (hinv.2.2.1 1 (by simp)).2.2
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have hAY0 : Avoids (fun u v => σ (c u v)) (Y' 0) ![k, k - h 0, k2] := by
          have hr := hA0_raw.1.recolor σ
          have hkeq : (fun i : Fin 3 => Function.update (![k, k, k2] : Fin 3 → ℕ) 0 (k - h 0) (σ.symm i)) = ![k, k - h 0, k2] :=
            fin3_eq_of_012 (by rw [show σ.symm 0 = 1 by decide]; simp)
              (by rw [show σ.symm 1 = 0 by decide]; simp)
              (by rw [show σ.symm 2 = 2 by decide]; simp)
          rwa [hkeq] at hr
        have hY0bd := hboot_run0 (fun u v => σ (c u v)) (fun u v => congrArg σ (hsym u v)) (Y' 0) k (k - h 0) k2 hY0ne hAY0
        have hAY1 : Avoids c (Y' 1) ![k, k - h 1, k2] := by
          have hkeq : Function.update (![k, k, k2] : Fin 3 → ℕ) 1 (k - h 1) = ![k, k - h 1, k2] :=
            fin3_eq_of_012 (by simp) (by simp) (by simp)
          have hA1 := hA1_raw.1
          rwa [hkeq] at hA1
        have hY1bd := hboot_run1 c hsym (Y' 1) k (k - h 1) k2 hY1ne hAY1
        have hs0 : ((k - h 0 : ℕ) : ℝ) = (k : ℝ) - (h 0 : ℝ) := by rw [Nat.cast_sub (by omega : h 0 ≤ k)]
        have hs1 : ((k - h 1 : ℕ) : ℝ) = (k : ℝ) - (h 1 : ℝ) := by rw [Nat.cast_sub (by omega : h 1 ≤ k)]
        rw [hs0] at hY0bd; rw [hs1] at hY1bd
        have hh2R : (h 2 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast (by omega : h 2 ≤ k2)
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hm0 := mul_le_mul_of_nonneg_left hY0bd (le_of_lt hJ0R)
        have hm1 := mul_le_mul_of_nonneg_left hY1bd (le_of_lt hJ1R)
        nlinarith only [hm0, hm1, hh2R, hk_nn, hRR, hUR, hR_eq, hU_eq]
      have hmain := hrun c hsym W X0 hW2 hX0W hX0f
        (fun v hv => by obtain ⟨z, hz, hd0, hd1, _⟩ := hin v hv; exact ⟨z, hz, hd0, hd1⟩)
        ((1 + J0 + J1) * (H * (k : ℝ) + T * (k2 : ℝ)) + (J0 * Cb0 + J1 * Cb1)) hDstar
      have hden : 0 < 1 + J0 + J1 := by linarith only [hJ0R, hJ1R]
      have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hden)
      have hlhs : (1 + J0 + J1) * Real.log (W.card : ℝ) / (1 + J0 + J1) = Real.log (W.card : ℝ) := by
        field_simp [ne_of_gt hden]
      have hrhs : ((1 + J0 + J1) * (H * (k : ℝ) + T * (k2 : ℝ)) + (J0 * Cb0 + J1 * Cb1) + C1) / (1 + J0 + J1) =
          H * (k : ℝ) + T * (k2 : ℝ) + Ctot := by
        dsimp [Ctot]; field_simp [ne_of_gt hden]; ring
      linarith only [hdiv, hlhs, hrhs]
    · have hm2f : (cell.mode == 2) = false := beq_false_of_ne hm2
      simp only [hm2f, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hm3 : cell.mode = 3
      · simp only [hm3, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hJ0, hJ0u⟩, ha0⟩, hL0⟩, hK0⟩, hD0⟩, hJ1⟩, hJ1u⟩, ha1⟩, hL1⟩, hK1⟩, hD1⟩, hJ2⟩, hJ2u⟩, hS2⟩, hRN⟩, hUN⟩, hboot0⟩, hws0⟩, hboot1⟩, hws1⟩, hh2line⟩, hk00⟩, hk01⟩, hk10⟩, hk11⟩
        set J0 : ℝ := (cell.J0N : ℝ) / DP
        set a0 : ℝ := (cell.a0N : ℝ) / DP
        set K0 : ℝ := (cell.K0N : ℝ) / DP
        set D0 : ℝ := (cell.D0N : ℝ) / DP
        set J1 : ℝ := (cell.J1N : ℝ) / DP
        set a1 : ℝ := (cell.a1N : ℝ) / DP
        set K1 : ℝ := (cell.K1N : ℝ) / DP
        set D1 : ℝ := (cell.D1N : ℝ) / DP
        set J2 : ℝ := (cell.J2N : ℝ) / DP
        set S2 : ℝ := (cell.S2N : ℝ) / DP
        set A2 : ℝ := (cell.A2N : ℝ) / DP
        set R : ℝ := ((HN * DP + cell.J0N * (HN - cell.D0N - cell.a0N) + cell.J1N * (HN - cell.D1N - cell.a1N) + cell.J2N * (HN - cell.A2N) : ℤ) : ℝ) / DP2
        set U : ℝ := ((TN * DP + cell.J0N * (TN - cell.K0N) + cell.J1N * (TN - cell.K1N) + cell.J2N * (TN - cell.S2N) : ℤ) : ℝ) / DP2
        have hJ0R : 0 < J0 := div_pos (by exact_mod_cast hJ0) hDPR
        have hJ1R : 0 < J1 := div_pos (by exact_mod_cast hJ1) hDPR
        have hJ2R : 0 < J2 := div_pos (by exact_mod_cast hJ2) hDPR
        have hRR : 0 < R := div_pos (by exact_mod_cast hRN) hDP2R
        have hUR : 0 < U := div_pos (by exact_mod_cast hUN) hDP2R
        have hJ0uR : J0 ≤ 19 / 5 := by dsimp [J0]; rw [div_le_div_iff₀ hDPR (by norm_num)]; exact_mod_cast hJ0u
        have hJ1uR : J1 ≤ 19 / 5 := by dsimp [J1]; rw [div_le_div_iff₀ hDPR (by norm_num)]; exact_mod_cast hJ1u
        have hJ2uR : J2 ≤ 19 / 5 := by dsimp [J2]; rw [div_le_div_iff₀ hDPR (by norm_num)]; exact_mod_cast hJ2u
        have hR_eq : R = H + J0 * (H - D0 - a0) + J1 * (H - D1 - a1) + J2 * (H - A2) := by
          dsimp [R, H, J0, D0, a0, J1, D1, a1, J2, A2]; push_cast; unfold DP2 DP; ring
        have hU_eq : U = T + J0 * (T - K0) + J1 * (T - K1) + J2 * (T - S2) := by
          dsimp [U, T, J0, K0, J1, K1, J2, S2]; push_cast; unfold DP2 DP; ring
        obtain ⟨Cb0, hCb0, hboot_run0⟩ := boot_line_of_check hboot0 hws0
        obtain ⟨Cb1, hCb1, hboot_run1⟩ := boot_line_of_check hboot1 hws1
        obtain ⟨C2, hC2, hh2_run⟩ := (checkH2Line_sound hprev hh2line).apply_any
        have hsc00 := checkMode3Corner_sound hJ0 hJ1 hJ2 hk00
        have hsc01 := checkMode3Corner_sound hJ0 hJ1 hJ2 hk01
        have hsc10 := checkMode3Corner_sound hJ0 hJ1 hJ2 hk10
        have hsc11 := checkMode3Corner_sound hJ0 hJ1 hJ2 hk11
        have hK_ok : ∀ z ∈ (Set.Icc c0 c1 ×ˢ Set.Icc v0 v1),
            (31 / 200 : ℝ) < q0 z.1 z.2 ∧ q0 z.1 z.2 < 1 ∧
            (31 / 200 : ℝ) < q1 z.1 z.2 ∧ q1 z.1 z.2 < 1 ∧
            (31 / 200 : ℝ) < q2 z.1 z.2 ∧ q2 z.1 z.2 < 1 ∧
            Real.exp (J1 * divK (q1 z.1 z.2) (3 / 10) + J2 * divK (q2 z.1 z.2) (3 / 10) - J0 * Real.log (q0 z.1 z.2) - J0 * a0) +
            Real.exp (J0 * divK (q0 z.1 z.2) (3 / 10) + J2 * divK (q2 z.1 z.2) (3 / 10) - J1 * Real.log (q1 z.1 z.2) - J1 * a1) +
            Real.exp (J0 * divK (q0 z.1 z.2) (3 / 10) + J1 * divK (q1 z.1 z.2) (3 / 10) - J2 * Real.log (q2 z.1 z.2) - J2 * S2) <
            (3581 / 5000 : ℝ) := by
          intro z hz
          have hlt_c : c0 < c1 := div_lt_div_of_pos_right (show (c0N : ℝ) < (c1N : ℝ) by exact_mod_cast hc01) hcDR
          have hlt_v : v0 < v1 := div_lt_div_of_pos_right (show (cell.v0N : ℝ) < (cell.v1N : ℝ) by exact_mod_cast hv01) hvDR
          obtain ⟨w00, w01, w10, w11, hw00, hw01, hw10, hw11, hwsum, hbil⟩ :=
            rect_bilinear_weights hlt_c hlt_v hz.1.1 hz.1.2 hz.2.1 hz.2.2
          have hq0_comb : q0 z.1 z.2 = w00 * q0 c0 v0 + w01 * q0 c0 v1 + w10 * q0 c1 v0 + w11 * q0 c1 v1 := by
            have := hbil 1 (-1) (-1 / 2) (1 / 2)
            have hrew : ∀ c v : ℝ, (1 : ℝ) + (-1) * c + (-1 / 2) * v + (1 / 2) * (c * v) = q0 c v := fun c v => by dsimp [q0]; ring
            rw [hrew, hrew, hrew, hrew, hrew] at this; exact this
          have hq1_comb : q1 z.1 z.2 = w00 * q1 c0 v0 + w01 * q1 c0 v1 + w10 * q1 c1 v0 + w11 * q1 c1 v1 := by
            have := hbil 0 0 (1 / 2) (-1 / 2)
            have hrew : ∀ c v : ℝ, (0 : ℝ) + 0 * c + (1 / 2) * v + (-1 / 2) * (c * v) = q1 c v := fun c v => by dsimp [q1]; ring
            rw [hrew, hrew, hrew, hrew, hrew] at this; exact this
          have hq2_comb : q2 z.1 z.2 = w00 * q2 c0 v0 + w01 * q2 c0 v1 + w10 * q2 c1 v0 + w11 * q2 c1 v1 := by
            have := hbil 0 1 0 0
            have hrew : ∀ c v : ℝ, (0 : ℝ) + 1 * c + 0 * v + 0 * (c * v) = q2 c v := fun c v => by dsimp [q2]; ring
            rw [hrew, hrew, hrew, hrew, hrew] at this; exact this
          rw [← (hcorner_eq c0N cell.v0N).1, ← (hcorner_eq c0N cell.v0N).2.1, ← (hcorner_eq c0N cell.v0N).2.2] at hsc00
          rw [← (hcorner_eq c0N cell.v1N).1, ← (hcorner_eq c0N cell.v1N).2.1, ← (hcorner_eq c0N cell.v1N).2.2] at hsc01
          rw [← (hcorner_eq c1N cell.v0N).1, ← (hcorner_eq c1N cell.v0N).2.1, ← (hcorner_eq c1N cell.v0N).2.2] at hsc10
          rw [← (hcorner_eq c1N cell.v1N).1, ← (hcorner_eq c1N cell.v1N).2.1, ← (hcorner_eq c1N cell.v1N).2.2] at hsc11
          have hp0l : (31 / 200 : ℝ) < q0 z.1 z.2 := by rw [hq0_comb]; exact convex4_gt hw00 hw01 hw10 hw11 hwsum hsc00.1 hsc01.1 hsc10.1 hsc11.1
          have hp0u : q0 z.1 z.2 < 1 := by rw [hq0_comb]; exact convex4_lt hw00 hw01 hw10 hw11 hwsum hsc00.2.1 hsc01.2.1 hsc10.2.1 hsc11.2.1
          have hp1l : (31 / 200 : ℝ) < q1 z.1 z.2 := by rw [hq1_comb]; exact convex4_gt hw00 hw01 hw10 hw11 hwsum hsc00.2.2.1 hsc01.2.2.1 hsc10.2.2.1 hsc11.2.2.1
          have hp1u : q1 z.1 z.2 < 1 := by rw [hq1_comb]; exact convex4_lt hw00 hw01 hw10 hw11 hwsum hsc00.2.2.2.1 hsc01.2.2.2.1 hsc10.2.2.2.1 hsc11.2.2.2.1
          have hp2l : (31 / 200 : ℝ) < q2 z.1 z.2 := by rw [hq2_comb]; exact convex4_gt hw00 hw01 hw10 hw11 hwsum hsc00.2.2.2.2.1 hsc01.2.2.2.2.1 hsc10.2.2.2.2.1 hsc11.2.2.2.2.1
          have hp2u : q2 z.1 z.2 < 1 := by rw [hq2_comb]; exact convex4_lt hw00 hw01 hw10 hw11 hwsum hsc00.2.2.2.2.2.1 hsc01.2.2.2.2.2.1 hsc10.2.2.2.2.2.1 hsc11.2.2.2.2.2.1
          refine ⟨hp0l, hp0u, hp1l, hp1u, hp2l, hp2u, ?_⟩
          let F3 : (Fin 3 → ℝ) → ℝ := fun q =>
            Real.exp (J1 * divK (q 1) (3 / 10) + J2 * divK (q 2) (3 / 10) - J0 * Real.log (q 0) - J0 * a0) +
            Real.exp (J0 * divK (q 0) (3 / 10) + J2 * divK (q 2) (3 / 10) - J1 * Real.log (q 1) - J1 * a1) +
            Real.exp (J0 * divK (q 0) (3 / 10) + J1 * divK (q 1) (3 / 10) - J2 * Real.log (q 2) - J2 * S2)
          have hconv3 := mode3_cost_convex (u0 := J0 * a0) (u1 := J1 * a1) (u2 := J2 * S2) hJ0R hJ1R hJ2R
          have hF_lt := convex_four_corners_le (F := F3)
            (q00 := ![q0 c0 v0, q1 c0 v0, q2 c0 v0]) (q01 := ![q0 c0 v1, q1 c0 v1, q2 c0 v1])
            (q10 := ![q0 c1 v0, q1 c1 v0, q2 c1 v0]) (q11 := ![q0 c1 v1, q1 c1 v1, q2 c1 v1])
            hw00 hw01 hw10 hw11 hwsum hconv3
            (fin3_in_Ioo (lt_trans (by norm_num) hsc00.1) hsc00.2.1 (lt_trans (by norm_num) hsc00.2.2.1) hsc00.2.2.2.1 (lt_trans (by norm_num) hsc00.2.2.2.2.1) hsc00.2.2.2.2.2.1)
            (fin3_in_Ioo (lt_trans (by norm_num) hsc01.1) hsc01.2.1 (lt_trans (by norm_num) hsc01.2.2.1) hsc01.2.2.2.1 (lt_trans (by norm_num) hsc01.2.2.2.2.1) hsc01.2.2.2.2.2.1)
            (fin3_in_Ioo (lt_trans (by norm_num) hsc10.1) hsc10.2.1 (lt_trans (by norm_num) hsc10.2.2.1) hsc10.2.2.2.1 (lt_trans (by norm_num) hsc10.2.2.2.2.1) hsc10.2.2.2.2.2.1)
            (fin3_in_Ioo (lt_trans (by norm_num) hsc11.1) hsc11.2.1 (lt_trans (by norm_num) hsc11.2.2.1) hsc11.2.2.2.1 (lt_trans (by norm_num) hsc11.2.2.2.2.1) hsc11.2.2.2.2.2.1)
            hsc00.2.2.2.2.2.2 hsc01.2.2.2.2.2.2 hsc10.2.2.2.2.2.2 hsc11.2.2.2.2.2.2
          simpa [F3, hq0_comb, hq1_comb, hq2_comb, Matrix.tail_cons] using hF_lt
        intro f hf
        have hq0c : Continuous (fun z : ℝ × ℝ => q0 z.1 z.2) := by dsimp [q0]; fun_prop
        have hq1c : Continuous (fun z : ℝ × ℝ => q1 z.1 z.2) := by dsimp [q1]; fun_prop
        have hq2c : Continuous (fun z : ℝ × ℝ => q2 z.1 z.2) := by dsimp [q2]; fun_prop
        obtain ⟨C1, hC1, hrun⟩ := compact_mode3_lift hc01R hv01R hJ0R hJ0uR hJ1R hJ1uR hJ2R hJ2uR hf q0 q1 q2 hq0c hq1c hq2c hK_ok
        set Ctot : ℝ := (J0 * Cb0 + J1 * Cb1 + J2 * C2 + C1) / (1 + J0 + J1 + J2)
        have hCtot_pos : 0 < Ctot := div_pos (by nlinarith only [hJ0R, hCb0, hJ1R, hCb1, hJ2R, hC2, hC1]) (by linarith only [hJ0R, hJ1R, hJ2R])
        refine ⟨Ctot, hCtot_pos, fun N c hsym W X0 k k2 hW2 hX0W hA hX0f hin => ?_⟩
        have hDstar : ∀ (h : Fin 3 → ℕ) (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)),
            MultiWalk c (Finset.univ : Finset (Fin 3)) X0 (fun _ => W) h X' Y' →
            J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
              J2 * Real.log ((Y' 2).card : ℝ) +
              (J0 * a0 * (h 0 : ℝ) + J1 * a1 * (h 1 : ℝ) + J2 * S2 * (h 2 : ℝ)) ≤
              (1 + J0 + J1 + J2) * (H * (k : ℝ) + T * (k2 : ℝ)) + (J0 * Cb0 + J1 * Cb1 + J2 * C2) := by
          intro h X' Y' hw
          have hinv := hw.invariants (fun _ _ => hX0W)
          have hA0_raw := hw.avoids_terminal hsym (fun _ _ => hX0W) (Finset.mem_univ (0 : Fin 3)) hA
          have hA1_raw := hw.avoids_terminal hsym (fun _ _ => hX0W) (Finset.mem_univ (1 : Fin 3)) hA
          have hA2_raw := hw.avoids_terminal hsym (fun _ _ => hX0W) (Finset.mem_univ (2 : Fin 3)) hA
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hA0_raw hA1_raw hA2_raw
          have hY0ne : (Y' 0).Nonempty := (hinv.2.2.1 0 (Finset.mem_univ _)).2.2
          have hY1ne : (Y' 1).Nonempty := (hinv.2.2.1 1 (Finset.mem_univ _)).2.2
          have hY2ne : (Y' 2).Nonempty := (hinv.2.2.1 2 (Finset.mem_univ _)).2.2
          let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
          have hAY0 : Avoids (fun u v => σ (c u v)) (Y' 0) ![k, k - h 0, k2] := by
            have hr := hA0_raw.1.recolor σ
            have hkeq : (fun i : Fin 3 => Function.update (![k, k, k2] : Fin 3 → ℕ) 0 (k - h 0) (σ.symm i)) = ![k, k - h 0, k2] :=
              fin3_eq_of_012 (by rw [show σ.symm 0 = 1 by decide]; simp)
                (by rw [show σ.symm 1 = 0 by decide]; simp)
                (by rw [show σ.symm 2 = 2 by decide]; simp)
            rwa [hkeq] at hr
          have hY0bd := hboot_run0 (fun u v => σ (c u v)) (fun u v => congrArg σ (hsym u v)) (Y' 0) k (k - h 0) k2 hY0ne hAY0
          have hAY1 : Avoids c (Y' 1) ![k, k - h 1, k2] := by
            have hkeq : Function.update (![k, k, k2] : Fin 3 → ℕ) 1 (k - h 1) = ![k, k - h 1, k2] :=
              fin3_eq_of_012 (by simp) (by simp) (by simp)
            have hA1 := hA1_raw.1
            rwa [hkeq] at hA1
          have hY1bd := hboot_run1 c hsym (Y' 1) k (k - h 1) k2 hY1ne hAY1
          have hAY2 : Avoids c (Y' 2) ![k, k, k2 - h 2] := by
            have hkeq : Function.update (![k, k, k2] : Fin 3 → ℕ) 2 (k2 - h 2) = ![k, k, k2 - h 2] :=
              fin3_eq_of_012 (by simp) (by simp) (by simp)
            have hA2 := hA2_raw.1
            rwa [hkeq] at hA2
          have hY2bd := hh2_run c hsym (Y' 2) k (k2 - h 2) hY2ne hAY2
          have hs0 : ((k - h 0 : ℕ) : ℝ) = (k : ℝ) - (h 0 : ℝ) := by rw [Nat.cast_sub (by omega : h 0 ≤ k)]
          have hs1 : ((k - h 1 : ℕ) : ℝ) = (k : ℝ) - (h 1 : ℝ) := by rw [Nat.cast_sub (by omega : h 1 ≤ k)]
          have hs2 : ((k2 - h 2 : ℕ) : ℝ) = (k2 : ℝ) - (h 2 : ℝ) := by rw [Nat.cast_sub (by omega : h 2 ≤ k2)]
          rw [hs0] at hY0bd; rw [hs1] at hY1bd; rw [hs2] at hY2bd
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hk2_nn : (0 : ℝ) ≤ (k2 : ℝ) := Nat.cast_nonneg k2
          have hm0 := mul_le_mul_of_nonneg_left hY0bd (le_of_lt hJ0R)
          have hm1 := mul_le_mul_of_nonneg_left hY1bd (le_of_lt hJ1R)
          have hm2 := mul_le_mul_of_nonneg_left hY2bd (le_of_lt hJ2R)
          nlinarith only [hm0, hm1, hm2, hk_nn, hk2_nn, hRR, hUR, hR_eq, hU_eq]
        have hmain := hrun c hsym W X0 hW2 hX0W hX0f hin
          ((1 + J0 + J1 + J2) * (H * (k : ℝ) + T * (k2 : ℝ)) + (J0 * Cb0 + J1 * Cb1 + J2 * C2)) hDstar
        have hden : 0 < 1 + J0 + J1 + J2 := by linarith only [hJ0R, hJ1R, hJ2R]
        have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hden)
        have hlhs : (1 + J0 + J1 + J2) * Real.log (W.card : ℝ) / (1 + J0 + J1 + J2) = Real.log (W.card : ℝ) := by
          field_simp [ne_of_gt hden]
        have hrhs : ((1 + J0 + J1 + J2) * (H * (k : ℝ) + T * (k2 : ℝ)) + (J0 * Cb0 + J1 * Cb1 + J2 * C2) + C1) / (1 + J0 + J1 + J2) =
            H * (k : ℝ) + T * (k2 : ℝ) + Ctot := by
          dsimp [Ctot]; field_simp [ne_of_gt hden]; ring
        linarith only [hdiv, hlhs, hrhs]
      · have hm3f : (cell.mode == 3) = false := beq_false_of_ne hm3
        simp [hm3f] at hchk

private lemma checkH2CellChunk_sound {lines : List (ℤ × ℤ)} {HN TN c0N c1N cD : ℤ}
    (hprev : ∀ i (hi : i < lines.length), H2Bound ((lines[i]).1 / DP) ((lines[i]).2 / DP))
    (hcD : 0 < cD) (hc0 : 0 ≤ c0N) (hc01 : c0N < c1N) (hc1 : c1N < cD) :
    ∀ (cells : List H2Cell) (curN curD endN endD : ℤ),
      0 < curD → 0 < endD → cells ≠ [] →
      checkH2CellChunk lines HN TN c0N c1N cD curN curD endN endD cells = true →
      SparseRegionBound ((HN : ℝ) / DP) ((TN : ℝ) / DP)
        (Set.Icc ((c0N : ℝ) / cD) ((c1N : ℝ) / cD) ×ˢ Set.Icc ((curN : ℝ) / curD) ((endN : ℝ) / endD))
  | [], _, _, _, _, _, _, hne, _ => absurd rfl hne
  | [cell], curN, curD, endN, endD, hcurD, hendD, _, hchk => by
    simp only [checkH2CellChunk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hvD, hv0⟩, hv01⟩, hv1⟩, heq0⟩, hcell⟩, heq1⟩
    have hcur_eq : (curN : ℝ) / curD = (cell.v0N : ℝ) / cell.vD := by
      rw [div_eq_div_iff (by exact_mod_cast ne_of_gt hcurD) (by exact_mod_cast ne_of_gt hvD)]
      have : (cell.v0N : ℝ) * curD = (curN : ℝ) * cell.vD := by exact_mod_cast heq0
      linarith only [this]
    have hend_eq : (endN : ℝ) / endD = (cell.v1N : ℝ) / cell.vD := by
      rw [div_eq_div_iff (by exact_mod_cast ne_of_gt hendD) (by exact_mod_cast ne_of_gt hvD)]
      have : (cell.v1N : ℝ) * endD = (endN : ℝ) * cell.vD := by exact_mod_cast heq1
      linarith only [this]
    rw [hcur_eq, hend_eq]
    exact checkH2Cell_sound hprev hcD hc0 hc01 hc1 hvD hv0 hv01 hv1 hcell
  | cell :: nxt :: rest, curN, curD, endN, endD, hcurD, hendD, _, hchk => by
    rw [checkH2CellChunk] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hvD, hv0⟩, hv01⟩, hv1⟩, heq0⟩, hcell⟩, hrest⟩
    have hcur_eq : (curN : ℝ) / curD = (cell.v0N : ℝ) / cell.vD := by
      rw [div_eq_div_iff (by exact_mod_cast ne_of_gt hcurD) (by exact_mod_cast ne_of_gt hvD)]
      have : (cell.v0N : ℝ) * curD = (curN : ℝ) * cell.vD := by exact_mod_cast heq0
      linarith only [this]
    have h1 := checkH2Cell_sound hprev hcD hc0 hc01 hc1 hvD hv0 hv01 hv1 hcell
    have h2 := checkH2CellChunk_sound hprev hcD hc0 hc01 hc1 (nxt :: rest) cell.v1N cell.vD endN endD
      hvD hendD (List.cons_ne_nil _ _) hrest
    have hunion := h1.union h2
    intro f hf
    obtain ⟨C, hC, hrun⟩ := hunion f hf
    refine ⟨C, hC, fun N c hsym W X0 k k2 hW2 hX0W hA hX0f hin => ?_⟩
    apply hrun N c hsym W X0 k k2 hW2 hX0W hA hX0f
    intro v hv
    obtain ⟨z, hz, hd⟩ := hin v hv
    refine ⟨z, ?_, hd⟩
    rcases le_total z.2 ((cell.v1N : ℝ) / cell.vD) with hle | hge
    · exact Or.inl ⟨hz.1, ⟨hcur_eq ▸ hz.2.1, hle⟩⟩
    · exact Or.inr ⟨hz.1, ⟨hge, hz.2.2⟩⟩

@[expose] public def H2StripCovered (lines : List (ℤ × ℤ)) (HN TN : ℤ) :
    ℤ → ℤ → ℤ → ℤ → List H2Strip → Prop
  | curN, curD, endN, endD, [] => curN * endD = endN * curD
  | curN, curD, endN, endD, sp :: rest =>
      0 < sp.cD ∧ 0 ≤ sp.c0N ∧ sp.c0N < sp.c1N ∧ sp.c1N < sp.cD ∧
      sp.c0N * curD = curN * sp.cD ∧ sp.cells ≠ [] ∧
      checkH2CellChunk lines HN TN sp.c0N sp.c1N sp.cD 0 1 1 1 sp.cells = true ∧
      H2StripCovered lines HN TN sp.c1N sp.cD endN endD rest

private lemma H2StripCovered_sound {lines : List (ℤ × ℤ)} {HN TN : ℤ}
    (hprev : ∀ i (hi : i < lines.length), H2Bound ((lines[i]).1 / DP) ((lines[i]).2 / DP)) :
    ∀ (strips : List H2Strip) (curN curD endN endD : ℤ),
      0 < curD → 0 < endD → strips ≠ [] →
      H2StripCovered lines HN TN curN curD endN endD strips →
      SparseRegionBound ((HN : ℝ) / DP) ((TN : ℝ) / DP)
        (Set.Icc ((curN : ℝ) / curD) ((endN : ℝ) / endD) ×ˢ Set.Icc (0 : ℝ) 1)
  | [], _, _, _, _, _, _, hne, _ => absurd rfl hne
  | [sp], curN, curD, endN, endD, hcurD, hendD, _, hcov => by
    rcases hcov with ⟨hcD, hc0, hc01, hc1, heq0, hneC, hchkC, heq1⟩
    have hcur_eq : (curN : ℝ) / curD = (sp.c0N : ℝ) / sp.cD := by
      rw [div_eq_div_iff (by exact_mod_cast ne_of_gt hcurD) (by exact_mod_cast ne_of_gt hcD)]
      have : (sp.c0N : ℝ) * curD = (curN : ℝ) * sp.cD := by exact_mod_cast heq0
      linarith only [this]
    have hend_eq : (endN : ℝ) / endD = (sp.c1N : ℝ) / sp.cD := by
      rw [div_eq_div_iff (by exact_mod_cast ne_of_gt hendD) (by exact_mod_cast ne_of_gt hcD)]
      have : (sp.c1N : ℝ) * endD = (endN : ℝ) * sp.cD := by exact_mod_cast heq1
      linarith only [this]
    rw [hcur_eq, hend_eq]
    simpa using checkH2CellChunk_sound hprev hcD hc0 hc01 hc1 sp.cells 0 1 1 1 one_pos one_pos hneC hchkC
  | sp :: nxt :: rest, curN, curD, endN, endD, hcurD, hendD, _, hcov => by
    rcases hcov with ⟨hcD, hc0, hc01, hc1, heq0, hneC, hchkC, hrest⟩
    have hcur_eq : (curN : ℝ) / curD = (sp.c0N : ℝ) / sp.cD := by
      rw [div_eq_div_iff (by exact_mod_cast ne_of_gt hcurD) (by exact_mod_cast ne_of_gt hcD)]
      have : (sp.c0N : ℝ) * curD = (curN : ℝ) * sp.cD := by exact_mod_cast heq0
      linarith only [this]
    have h1 : SparseRegionBound ((HN : ℝ) / DP) ((TN : ℝ) / DP)
        (Set.Icc ((sp.c0N : ℝ) / sp.cD) ((sp.c1N : ℝ) / sp.cD) ×ˢ Set.Icc (0 : ℝ) 1) := by
      simpa using checkH2CellChunk_sound hprev hcD hc0 hc01 hc1 sp.cells 0 1 1 1 one_pos one_pos hneC hchkC
    have h2 := H2StripCovered_sound hprev (nxt :: rest) sp.c1N sp.cD endN endD
      hcD hendD (List.cons_ne_nil _ _) hrest
    have hunion := h1.union h2
    intro f hf
    obtain ⟨C, hC, hrun⟩ := hunion f hf
    refine ⟨C, hC, fun N c hsym W X0 k k2 hW2 hX0W hA hX0f hin => ?_⟩
    apply hrun N c hsym W X0 k k2 hW2 hX0W hA hX0f
    intro v hv
    obtain ⟨z, hz, hd⟩ := hin v hv
    refine ⟨z, ?_, hd⟩
    rcases le_total z.1 ((sp.c1N : ℝ) / sp.cD) with hle | hge
    · exact Or.inl ⟨⟨hcur_eq ▸ hz.1.1, hle⟩, hz.2⟩
    · exact Or.inr ⟨⟨hge, hz.1.2⟩, hz.2⟩

public theorem checkH2Stage_sound {lines : List (ℤ × ℤ)} {SN AN TN HN s3N : ℤ} {joinIdx : Option ℕ}
    {strips : List H2Strip}
    (hprev : ∀ i (hi : i < lines.length), H2Bound ((lines[i]).1 / DP) ((lines[i]).2 / DP))
    (hhdr : checkH2StageHeader lines SN AN TN HN s3N joinIdx = true)
    (hne : strips ≠ [])
    (hcov : H2StripCovered lines HN TN 0 1 s3N DP strips) :
    H2Bound ((SN : ℝ) / DP) ((AN : ℝ) / DP) := by
  have hDP : (0 : ℤ) < DP := by unfold DP; positivity
  have hDPR : (0 : ℝ) < DP := by exact_mod_cast hDP
  have hDE : (0 : ℤ) < DEXP_S := by unfold DEXP_S; positivity
  have hDER : (0 : ℝ) < DEXP_S := by exact_mod_cast hDE
  unfold checkH2StageHeader at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨hTN, hTleS⟩, hHN⟩, hAN⟩, hs3pos⟩, hs3lt⟩, heS⟩, hexpS⟩, hjoin_chk⟩
  set S : ℝ := (SN : ℝ) / DP
  set A : ℝ := (AN : ℝ) / DP
  set T : ℝ := (TN : ℝ) / DP
  set H : ℝ := (HN : ℝ) / DP
  set s3 : ℝ := (s3N : ℝ) / DP
  have hT0 : 0 < T := div_pos (by exact_mod_cast hTN) hDPR
  have hH0 : 0 < H := div_pos (by exact_mod_cast hHN) hDPR
  have hA0 : 0 < A := div_pos (by exact_mod_cast hAN) hDPR
  have hS0 : 0 < S := div_pos (by exact_mod_cast lt_of_lt_of_le hTN hTleS) hDPR
  have hs3_lt : s3 < 1 := (div_lt_one hDPR).mpr (by exact_mod_cast hs3lt)
  have hs3_gt : Real.exp (-S) < s3 := by
    have hlb := expLB_div_le_exp SN DP 12 DEXP_S hDP hDE
    have heSR : (0 : ℝ) < (expLB SN DP 12 DEXP_S : ℝ) := by exact_mod_cast heS
    have h1 : Real.exp (-S) ≤ (DEXP_S : ℝ) / (expLB SN DP 12 DEXP_S : ℝ) := by
      rw [Real.exp_neg, le_div_iff₀ heSR]
      have hm := mul_le_mul_of_nonneg_left hlb (le_of_lt (inv_pos.mpr (Real.exp_pos S)))
      rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos S))] at hm
      have hm2 := mul_le_mul_of_nonneg_right hm (le_of_lt hDER)
      have hrew : (Real.exp S)⁻¹ * ((expLB SN DP 12 DEXP_S : ℝ) / DEXP_S) * DEXP_S =
          (Real.exp S)⁻¹ * (expLB SN DP 12 DEXP_S : ℝ) := by field_simp [ne_of_gt hDER]
      linarith only [hm2, hrew]
    have h2 : (DEXP_S : ℝ) / (expLB SN DP 12 DEXP_S : ℝ) < s3 := by
      dsimp [s3]; rw [div_lt_div_iff₀ heSR hDPR]
      have hI : (DP : ℝ) * DEXP_S < (s3N : ℝ) * (expLB SN DP 12 DEXP_S : ℝ) := by exact_mod_cast hexpS
      linarith only [hI]
    exact lt_of_le_of_lt h1 h2
  have hreg := H2StripCovered_sound hprev strips 0 1 s3N DP one_pos hDP hne hcov
  have hsparse : ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (W : Finset (Fin N)) (k k2 : ℕ), 2 ≤ W.card → Avoids c W ![k, k, k2] →
          (∀ v ∈ W, ((colorNbhd c W 2 v).card : ℝ) < s3 * ((W.card : ℝ) - 1)) →
          Real.log W.card ≤ H * (k : ℝ) + T * (k2 : ℝ) + C1 := by
    obtain ⟨C1, hC1, hrun⟩ := hreg (1 / 2) (by norm_num)
    refine ⟨C1, hC1, fun N c hsym W k k2 hW2 hA hdeg2 => ?_⟩
    have hW1_pos : (0 : ℝ) < (W.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW2
      linarith only [this]
    let W01 : Finset (Fin N) := W.filter fun v => (colorNbhd c W 1 v).card ≤ (colorNbhd c W 0 v).card
    let W10 : Finset (Fin N) := W.filter fun v => (colorNbhd c W 0 v).card ≤ (colorNbhd c W 1 v).card
    have hWcov : W ⊆ W01 ∪ W10 := by
      intro v hv
      rw [Finset.mem_union]
      rcases le_total ((colorNbhd c W 1 v).card) ((colorNbhd c W 0 v).card) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hv, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hv, h⟩)
    have hcard_sum : (W.card : ℝ) ≤ (W01.card : ℝ) + (W10.card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hWcov) (Finset.card_union_le W01 W10)
    have hmap : ∀ (c' : Fin N → Fin N → Fin 3) (v : Fin N), v ∈ W →
        (colorNbhd c' W 1 v).card ≤ (colorNbhd c' W 0 v).card →
        ((colorNbhd c' W 2 v).card : ℝ) < s3 * ((W.card : ℝ) - 1) →
        ∃ z ∈ (Set.Icc (0 : ℝ) s3 ×ˢ Set.Icc (0 : ℝ) 1),
          ((colorNbhd c' W 0 v).card : ℝ) = ((1 - z.1) * (2 - z.2) / 2) * ((W.card : ℝ) - 1) ∧
          ((colorNbhd c' W 1 v).card : ℝ) = (z.2 * (1 - z.1) / 2) * ((W.card : ℝ) - 1) ∧
          ((colorNbhd c' W 2 v).card : ℝ) = z.1 * ((W.card : ℝ) - 1) := by
      intro c' v hv hd10 hd2
      have hsum_deg := sum_card_colorNbhd c' W hv
      rw [Fin.sum_univ_three] at hsum_deg
      have hsumR : ((colorNbhd c' W 0 v).card : ℝ) + ((colorNbhd c' W 1 v).card : ℝ) +
          ((colorNbhd c' W 2 v).card : ℝ) = (W.card : ℝ) - 1 := by
        have h1 : (W.card : ℝ) = ((W.card - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ W.card), Nat.cast_one]; ring
        have h2 : ((colorNbhd c' W 0 v).card : ℝ) + ((colorNbhd c' W 1 v).card : ℝ) +
            ((colorNbhd c' W 2 v).card : ℝ) = ((W.card - 1 : ℕ) : ℝ) := by
          exact_mod_cast hsum_deg
        linarith only [h1, h2]
      set p3 : ℝ := ((colorNbhd c' W 2 v).card : ℝ) / ((W.card : ℝ) - 1)
      have hp3_0 : 0 ≤ p3 := by dsimp [p3]; positivity
      have hp3_lt : p3 < s3 := (div_lt_iff₀ hW1_pos).mpr hd2
      have h1mp3 : 0 < 1 - p3 := by linarith only [hp3_lt, hs3_lt]
      set vc : ℝ := 2 * ((colorNbhd c' W 1 v).card : ℝ) / ((1 - p3) * ((W.card : ℝ) - 1))
      have hvc_0 : 0 ≤ vc := by dsimp [vc]; positivity
      have hvc_1 : vc ≤ 1 := by
        dsimp [vc]; rw [div_le_one (mul_pos h1mp3 hW1_pos)]
        have hd10R : ((colorNbhd c' W 1 v).card : ℝ) ≤ ((colorNbhd c' W 0 v).card : ℝ) := by exact_mod_cast hd10
        have hp3W : p3 * ((W.card : ℝ) - 1) = ((colorNbhd c' W 2 v).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hW1_pos)
        linarith only [hsumR, hd10R, hp3W]
      refine ⟨(p3, vc), ⟨⟨hp3_0, le_of_lt hp3_lt⟩, ⟨hvc_0, hvc_1⟩⟩, ?_, ?_, ?_⟩
      · have hp3W : p3 * ((W.card : ℝ) - 1) = ((colorNbhd c' W 2 v).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hW1_pos)
        have hvcW : vc * (1 - p3) / 2 * ((W.card : ℝ) - 1) = ((colorNbhd c' W 1 v).card : ℝ) := by
          dsimp [vc]; field_simp [ne_of_gt h1mp3, ne_of_gt hW1_pos]
        have hrew : (1 - p3) * (2 - vc) / 2 * ((W.card : ℝ) - 1) =
            ((W.card : ℝ) - 1) - p3 * ((W.card : ℝ) - 1) - vc * (1 - p3) / 2 * ((W.card : ℝ) - 1) := by ring
        linarith only [hrew, hp3W, hvcW, hsumR]
      · dsimp [vc]; field_simp [ne_of_gt h1mp3, ne_of_gt hW1_pos]
      · dsimp [p3]; field_simp [ne_of_gt hW1_pos]
    by_cases h01 : (1 / 2 : ℝ) * (W.card : ℝ) ≤ (W01.card : ℝ)
    · refine hrun N c hsym W W01 k k2 hW2 (Finset.filter_subset _ _) hA h01 fun v hv => ?_
      have hfv := Finset.mem_filter.mp hv
      simpa using hmap c v hfv.1 hfv.2 (hdeg2 v hfv.1)
    · have h10 : (1 / 2 : ℝ) * (W.card : ℝ) ≤ (W10.card : ℝ) := by linarith only [hcard_sum, h01]
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let c' : Fin N → Fin N → Fin 3 := fun u v => σ (c u v)
      have hsym' : ∀ u v, c' u v = c' v u := fun u v => congrArg σ (hsym u v)
      have hA' : Avoids c' W ![k, k, k2] := by
        have hr := hA.recolor σ
        have hkeq : (fun i : Fin 3 => (![k, k, k2] : Fin 3 → ℕ) (σ.symm i)) = ![k, k, k2] :=
          fin3_eq_of_012 (by rw [show σ.symm 0 = 1 by decide]; rfl)
            (by rw [show σ.symm 1 = 0 by decide]; rfl)
            (by rw [show σ.symm 2 = 2 by decide])
        rwa [hkeq] at hr
      refine hrun N c' hsym' W W10 k k2 hW2 (Finset.filter_subset _ _) hA' h10 fun v hv => ?_
      have hfv := Finset.mem_filter.mp hv
      have h0eq : colorNbhd c' W 0 v = colorNbhd c W 1 v := by
        simpa [c', show σ.symm 0 = 1 by decide] using colorNbhd_recolor c W σ 0 v
      have h1eq : colorNbhd c' W 1 v = colorNbhd c W 0 v := by
        simpa [c', show σ.symm 1 = 0 by decide] using colorNbhd_recolor c W σ 1 v
      have h2eq : colorNbhd c' W 2 v = colorNbhd c W 2 v := by
        simpa [c', show σ.symm 2 = 2 by decide] using colorNbhd_recolor c W σ 2 v
      simpa using hmap c' v hfv.1 (by rw [h0eq, h1eq]; exact hfv.2) (by rw [h2eq]; exact hdeg2 v hfv.1)
  cases joinIdx with
  | none =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hjoin_chk
    rcases hjoin_chk with ⟨hTS, hAH⟩
    have hS_eq : S = T := by dsimp [S, T]; rw [hTS]
    have hA_eq : A = H := by dsimp [A, H]; rw [hAH]
    rw [hS_eq, hA_eq]
    exact H2Bound.of_direct_sparse hH0 hT0 (hS_eq ▸ hs3_gt) hs3_lt hsparse
  | some j =>
    cases hj : lines[j]? with
    | none => simp [hj] at hjoin_chk
    | some p0 =>
      simp only [hj, Bool.and_eq_true, decide_eq_true_eq] at hjoin_chk
      rcases hjoin_chk with ⟨⟨⟨hA0N, hTS⟩, hSS0⟩, hjineq⟩
      have hjlt : j < lines.length := (List.getElem?_eq_some_iff.mp hj).1
      have hp0eq : lines[j] = p0 := (List.getElem?_eq_some_iff.mp hj).2
      have hPrev : H2Bound ((p0.1 : ℝ) / DP) ((p0.2 : ℝ) / DP) := hp0eq ▸ hprev j hjlt
      have hA0pos : 0 < (p0.2 : ℝ) / DP := div_pos (by exact_mod_cast hA0N) hDPR
      have hTSR : T < S := div_lt_div_of_pos_right (by exact_mod_cast hTS) hDPR
      have hSS0R : S < (p0.1 : ℝ) / DP := div_lt_div_of_pos_right (by exact_mod_cast hSS0) hDPR
      have hjoinR : ((p0.2 : ℝ) / DP) * (S - T) + H * ((p0.1 : ℝ) / DP - S) ≤ A * ((p0.1 : ℝ) / DP - T) := by
        have hI : (p0.2 : ℝ) * (SN - TN) + (HN : ℝ) * (p0.1 - SN) ≤ (AN : ℝ) * (p0.1 - TN) := by
          exact_mod_cast hjineq
        have hlhs : ((p0.2 : ℝ) / DP) * (S - T) + H * ((p0.1 : ℝ) / DP - S) =
            ((p0.2 : ℝ) * (SN - TN) + (HN : ℝ) * (p0.1 - SN)) / (DP : ℝ) ^ 2 := by
          dsimp [S, T, H]; ring
        have hrhs : A * ((p0.1 : ℝ) / DP - T) = ((AN : ℝ) * (p0.1 - TN)) / (DP : ℝ) ^ 2 := by
          dsimp [A, T]; ring
        rw [hlhs, hrhs]; exact div_le_div_of_nonneg_right hI (sq_nonneg _)
      exact H2Bound.of_slope_join hPrev hT0 hTSR hSS0R hA0pos hH0 hA0 hjoinR hs3_gt hs3_lt hsparse

end ThreeColorDiagonalRamseyImpl
