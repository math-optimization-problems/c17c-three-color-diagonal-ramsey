module

public import ThreeColorDiagonalRamseyImpl.Elementary

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import ThreeColorDiagonalRamseyImpl.SchurThreeCore


namespace ThreeColorDiagonalRamseyImpl


public structure Schur2Params where
  thN : ℤ
  thD : ℤ
  tN : ℤ
  tD : ℤ
  hN : ℤ
  hD : ℤ
  pStarN : ℤ
  pStarD : ℤ
  JStarN : ℤ
  JStarD : ℤ
  a0N : ℤ
  a0D : ℤ
  beta0N : ℤ
  beta0D : ℤ
  M : ℤ
  AN : ℤ
  BN : ℤ
  bN : ℤ
  CnetN : ℤ
  CcertN : ℤ
  Slo : ℤ
  Shi : ℤ
  deriving Repr

public structure Strip2 where
  isBern : Bool
  lN : ℤ
  rN : ℤ
  dLR : ℤ
  uN : ℤ
  uD : ℤ
  deriving Repr

@[expose] public def DBOX : ℤ := (2 ^ 48 : ℕ)

@[expose] public def bernNum2 (P : Schur2Params) (lN rN dLR : ℤ) (i : ℕ) : ℤ :=
  let pden : ℤ := 16 * P.M * dLR
  let pden16 : ℤ := pden ^ 16
  let plN : ℤ := pden + P.bN * lN
  let prN : ℤ := pden + P.bN * rN
  let kN (m : ℕ) : ℤ := P.BN * plN ^ (16 - m) * prN ^ m
  let j : ℤ := (18 - i : ℕ)
  let ii : ℤ := (i : ℕ)
  let t0 : ℤ := if i ≤ 16 then j * (j - 1) * kN i * lN * lN else 0
  let t1 : ℤ := if 1 ≤ i ∧ i ≤ 17 then 2 * ii * j * kN (i - 1) * lN * rN else 0
  let t2 : ℤ := if 2 ≤ i then ii * (ii - 1) * kN (i - 2) * rN * rN else 0
  P.CcertN * 1224 * (dLR * dLR) * pden16 +
    P.AN * (j * lN + ii * rN) * 68 * dLR * pden16 +
    (t0 + t1 + t2)

@[expose] public def checkStrip2 (P : Schur2Params) (st : Strip2) : Bool :=
  if !(0 < st.dLR && st.lN < st.rN) then false
  else if !st.isBern then
    (List.range 19).all fun i => decide (bernNum2 P st.lN st.rN st.dLR i < 0)
  else
    let pden : ℤ := 16 * P.M * st.dLR
    let pden16 : ℤ := pden ^ 16
    let plN : ℤ := pden + P.bN * st.lN
    let prN : ℤ := pden + P.bN * st.rN
    if !(0 < plN && 0 < prN && 0 < st.uD) then false
    else
      let fden : ℤ := 1224 * P.M * (st.dLR * st.dLR) * pden16
      withInt (expLB st.uN st.uD 12 DBOX) fun eta =>
      if !(0 < eta) then false
      else
        let qN : ℤ := P.thD + P.thN
        let qD : ℤ := 2 * P.thD
        let dN : ℤ := P.thD - P.thN
        let dD : ℤ := P.thD
        let pl16 : ℤ := plN ^ 16
        let pr16 : ℤ := prN ^ 16
        let lin0 : ℤ := qD * st.dLR * st.uD + qN * st.lN * st.uD - st.uN * qD * st.dLR
        let lin1 : ℤ := qD * st.dLR * st.uD + qN * st.rN * st.uD - st.uN * qD * st.dLR
        let comActDen : ℤ := 4 * DBOX * DBOX * qD * dD * dD * st.dLR * st.uD * P.BN * pl16 * pr16
        let a0ActN : ℤ :=
          eta * lin0 * (4 * DBOX * dD * dD * P.BN * pl16 * pr16) -
          eta * eta * dN * dN * P.M * pden16 * (qD * st.dLR * st.uD * pr16)
        let a1ActN : ℤ :=
          eta * lin1 * (4 * DBOX * dD * dD * P.BN * pl16 * pr16) -
          eta * eta * dN * dN * P.M * pden16 * (qD * st.dLR * st.uD * pl16)
        withInt (expLB (P.tN * (st.lN + st.rN)) (2 * P.tD * st.dLR) 12 DBOX) fun etaP =>
        if !(0 < etaP) then false
        else
          let comPasDen : ℤ := P.hD * DBOX * (2 * P.tD * st.dLR)
          let a0PasN : ℤ := P.hN * etaP * (2 * P.tD * st.dLR + P.tN * (st.lN - st.rN))
          let a1PasN : ℤ := P.hN * etaP * (2 * P.tD * st.dLR + P.tN * (st.rN - st.lN))
          (List.range 19).all fun i =>
            let j : ℤ := (18 - i : ℕ)
            let ii : ℤ := (i : ℕ)
            let fn : ℤ := bernNum2 P st.lN st.rN st.dLR i
            decide (18 * fn * comActDen < (j * a0ActN + ii * a1ActN) * fden) &&
            decide (18 * fn * comPasDen < (j * a0PasN + ii * a1PasN) * fden)

@[expose] public def checkStripChunk2 (P : Schur2Params) (cN cD eN eD : ℤ) : List Strip2 → Bool
  | [] => decide (cN * eD = eN * cD)
  | st :: rest =>
      decide (st.lN * cD = cN * st.dLR) &&
      checkStrip2 P st &&
      checkStripChunk2 P st.rN st.dLR eN eD rest

@[expose] public def checkHeader2 (P : Schur2Params) : Bool :=
  decide (0 < P.thD && 0 < P.thN && P.thN < P.thD) &&
  decide (0 < P.tD && 0 < P.tN && P.tN < P.tD) &&
  decide (0 < P.hD && 0 < P.hN && P.hN ≤ P.hD) &&
  decide (0 < P.pStarD && 0 < P.pStarN && P.pStarN < P.pStarD) &&
  decide (0 < P.JStarD && 0 < P.JStarN) &&
  decide (0 < P.a0D && 0 < P.a0N && 0 < P.beta0D && 0 < P.beta0N) &&
  decide (0 < P.M && 0 < P.AN && 0 < P.BN && 0 < P.bN && 0 < P.CnetN && P.CnetN < P.CcertN) &&
  decide (P.a0N * (P.pStarD - P.pStarN) ≤ P.pStarN * P.a0D) &&
  let nExp : ℕ := ((2 * P.JStarN + P.JStarD - 1) / P.JStarD).toNat
  decide (P.beta0N * (P.a0D + P.a0N) ^ nExp * P.M <
      (P.CcertN - P.CnetN) * P.beta0D * (P.a0D ^ nExp)) &&
  let V0 : ℤ := -P.Slo
  decide (0 < V0 && P.bN * V0 ≤ 16 * P.M && P.CcertN + P.AN * P.Slo < 0 &&
      18 * P.a0D < P.a0N * V0) &&
  let eLeft : ℤ := expLB (P.a0N * V0) P.a0D 12 DBOX
  decide (0 < eLeft && P.BN * V0 * V0 * P.beta0D * DBOX < 4 * P.M * P.beta0N * eLeft) &&
  decide (1 ≤ P.Shi) &&
  let pHiN : ℤ := 16 * P.M + P.bN * P.Shi
  let pHiD : ℤ := 16 * P.M
  let pHiN16 : ℤ := pHiN ^ 16
  let pHiD16 : ℤ := pHiD ^ 16
  decide (400 * (P.CcertN + P.AN * P.Shi + P.M) * pHiD16 < 21 * P.BN * pHiN16 * P.Shi) &&
  let alpN : ℤ := 21 * P.thN - P.thD
  let alpD : ℤ := 20 * P.thD
  decide (0 < alpN && 18 * alpD < alpN * P.Shi && alpN * P.tD ≤ P.tN * alpD) &&
  let eRight : ℤ := expLB (alpN * P.Shi) alpD 12 DBOX
  let FhiN : ℤ := 4 * (P.CcertN + P.AN * P.Shi) * pHiD16 + P.BN * pHiN16 * P.Shi * P.Shi
  decide (0 < eRight && FhiN * P.hD * DBOX < 4 * P.M * pHiD16 * P.hN * eRight)


@[expose] public noncomputable def schur2Poly (A_v B_v b_v x y : ℝ) : ℝ :=
  A_v * (x + y) + B_v * (1 + b_v * (x + y) / 16) ^ 16 * (x * y)

public theorem schur2Poly_def (A_v B_v b_v x y : ℝ) :
    schur2Poly A_v B_v b_v x y = A_v * (x + y) + B_v * (1 + b_v * (x + y) / 16) ^ 16 * (x * y) := rfl

private noncomputable def Lfn (B_v b_v S : ℝ) : ℝ :=
  B_v * (1 + b_v * S / 16) ^ 16

private noncomputable def Ffn (c A_v B_v b_v S : ℝ) : ℝ :=
  c + A_v * S + Lfn B_v b_v S * S ^ 2 / 4

private lemma tangent_lb_exp {η u : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ Real.exp u) (x : ℝ) :
    η * (1 + x - u) ≤ Real.exp x := by
  by_cases h : 0 ≤ 1 + x - u
  · calc η * (1 + x - u) ≤ Real.exp u * (1 + x - u) := mul_le_mul_of_nonneg_right hη h
      _ ≤ Real.exp u * Real.exp (x - u) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x - u)]) (le_of_lt (Real.exp_pos u))
      _ = Real.exp x := by rw [← Real.exp_add]; ring_nf
  · push Not at h
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hη0 (le_of_lt h)) (le_of_lt (Real.exp_pos x))

private lemma bernstein18_linear (l r v : ℝ) :
    ∑ i ∈ Finset.range 19,
      ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
      (((18 - i : ℕ) : ℝ) * l + (i : ℝ) * r) / 18 = (1 - v) * l + v * r := by
  have h1 : ∑ i ∈ Finset.range 19, (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i = 1 := by
    have h := add_pow v (1 - v) 18
    rw [add_sub_cancel, one_pow] at h
    trans (∑ m ∈ Finset.range (18 + 1), v ^ m * (1 - v) ^ (18 - m) * (Nat.choose 18 m : ℝ))
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact h.symm
  have h17 : ∑ m ∈ Finset.range 18, (Nat.choose 17 m : ℝ) * (1 - v) ^ (17 - m) * v ^ m = 1 := by
    have h := add_pow v (1 - v) 17
    rw [add_sub_cancel, one_pow] at h
    trans (∑ m ∈ Finset.range (17 + 1), v ^ m * (1 - v) ^ (17 - m) * (Nat.choose 17 m : ℝ))
    · exact Finset.sum_congr rfl fun m _ => by ring
    · exact h.symm
  have hpart_r : ∑ i ∈ Finset.range 19,
      (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i * (i : ℝ) = 18 * v := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ m ∈ Finset.range 18,
        (Nat.choose 18 (m + 1) : ℝ) * (1 - v) ^ (18 - (m + 1)) * v ^ (m + 1) * ((m + 1 : ℕ) : ℝ) =
        18 * v * ((Nat.choose 17 m : ℝ) * (1 - v) ^ (17 - m) * v ^ m) := by
      intro m _
      have hch : (Nat.choose 18 (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) = 18 * (Nat.choose 17 m : ℝ) := by
        exact_mod_cast (by
          have := Nat.add_one_mul_choose_eq 17 m
          linarith : Nat.choose 18 (m + 1) * (m + 1) = 18 * Nat.choose 17 m)
      have hsub : 18 - (m + 1) = 17 - m := by omega
      rw [hsub, pow_succ]
      calc (Nat.choose 18 (m + 1) : ℝ) * (1 - v) ^ (17 - m) * (v ^ m * v) * ((m + 1 : ℕ) : ℝ)
          = ((Nat.choose 18 (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) * ((1 - v) ^ (17 - m) * v ^ m * v) := by ring
        _ = 18 * (Nat.choose 17 m : ℝ) * ((1 - v) ^ (17 - m) * v ^ m * v) := by rw [hch]
        _ = 18 * v * ((Nat.choose 17 m : ℝ) * (1 - v) ^ (17 - m) * v ^ m) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, h17, mul_one]
  have hpart_l : ∑ i ∈ Finset.range 19,
      (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i * ((18 - i : ℕ) : ℝ) = 18 * (1 - v) := by
    have hsum_lr : ∑ i ∈ Finset.range 19,
        (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i * (((18 - i : ℕ) : ℝ) + (i : ℝ)) = 18 := by
      have : ∀ i ∈ Finset.range 19, ((18 - i : ℕ) : ℝ) + (i : ℝ) = 18 := fun i hi => by
        have hi' : i ≤ 18 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact_mod_cast Nat.sub_add_cancel hi'
      calc ∑ i ∈ Finset.range 19,
            (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i * (((18 - i : ℕ) : ℝ) + (i : ℝ))
          = ∑ i ∈ Finset.range 19,
            (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i * 18 :=
              Finset.sum_congr rfl fun i hi => by rw [this i hi]
        _ = (∑ i ∈ Finset.range 19, (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) * 18 := by
              rw [Finset.sum_mul]
        _ = 18 := by rw [h1, one_mul]
    have hsplit : ∑ i ∈ Finset.range 19,
        (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i * (((18 - i : ℕ) : ℝ) + (i : ℝ)) =
        (∑ i ∈ Finset.range 19, (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i * ((18 - i : ℕ) : ℝ)) +
        (∑ i ∈ Finset.range 19, (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i * (i : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hcomb : ∑ i ∈ Finset.range 19,
      ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
      (((18 - i : ℕ) : ℝ) * l + (i : ℝ) * r) =
      l * (∑ i ∈ Finset.range 19, (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i * ((18 - i : ℕ) : ℝ)) +
      r * (∑ i ∈ Finset.range 19, (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i * (i : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  calc ∑ i ∈ Finset.range 19,
        ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
        (((18 - i : ℕ) : ℝ) * l + (i : ℝ) * r) / 18
      = (∑ i ∈ Finset.range 19,
        ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
        (((18 - i : ℕ) : ℝ) * l + (i : ℝ) * r)) / 18 := by rw [Finset.sum_div]
    _ = (l * (18 * (1 - v)) + r * (18 * v)) / 18 := by rw [hcomb, hpart_l, hpart_r]
    _ = (1 - v) * l + v * r := by ring

private lemma Ffn_bernstein_eq (c A_v B_v b_v l r v : ℝ) :
    let S := (1 - v) * l + v * r
    let pl := 1 + b_v * l / 16
    let pr := 1 + b_v * r / 16
    let k (m : ℕ) : ℝ := B_v * pl ^ (16 - m) * pr ^ m
    let f (i : ℕ) : ℝ :=
      let j : ℝ := (18 - i : ℕ)
      let ii : ℝ := (i : ℕ)
      let t0 : ℝ := if i ≤ 16 then j * (j - 1) * k i * l ^ 2 else 0
      let t1 : ℝ := if 1 ≤ i ∧ i ≤ 17 then 2 * ii * j * k (i - 1) * l * r else 0
      let t2 : ℝ := if 2 ≤ i then ii * (ii - 1) * k (i - 2) * r ^ 2 else 0
      c + A_v * (j * l + ii * r) / 18 + (t0 + t1 + t2) / 1224
    Ffn c A_v B_v b_v S =
      ∑ i ∈ Finset.range 19, ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) * f i := by
  intro S pl pr k f
  have h1 : ∑ i ∈ Finset.range 19, (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i = 1 := by
    have h := add_pow v (1 - v) 18
    rw [add_sub_cancel, one_pow] at h
    trans (∑ m ∈ Finset.range (18 + 1), v ^ m * (1 - v) ^ (18 - m) * (Nat.choose 18 m : ℝ))
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact h.symm
  have hlin : ∑ i ∈ Finset.range 19,
      ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
      (((18 - i : ℕ) : ℝ) * l + (i : ℝ) * r) / 18 = S := bernstein18_linear l r v
  have hL : Lfn B_v b_v S =
      ∑ m ∈ Finset.range 17, (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m := by
    have hSlin : 1 + b_v * S / 16 = (1 - v) * pl + v * pr := by dsimp [S, pl, pr]; ring
    rw [Lfn, hSlin]
    have hp := add_pow (v * pr) ((1 - v) * pl) 16
    rw [add_comm] at hp
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [k]; rw [mul_pow, mul_pow]; ring
  have hLS2 : Lfn B_v b_v S * S ^ 2 / 4 =
      ∑ i ∈ Finset.range 19,
        ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
        ((if i ≤ 16 then ((18 - i : ℕ) : ℝ) * (((18 - i : ℕ) : ℝ) - 1) * k i * l ^ 2 else 0) +
         (if 1 ≤ i ∧ i ≤ 17 then 2 * (i : ℝ) * ((18 - i : ℕ) : ℝ) * k (i - 1) * l * r else 0) +
         (if 2 ≤ i then (i : ℝ) * ((i : ℝ) - 1) * k (i - 2) * r ^ 2 else 0)) / 1224 := by
    have hS2 : S ^ 2 = (1 - v) ^ 2 * l ^ 2 + 2 * (1 - v) * v * l * r + v ^ 2 * r ^ 2 := by
      dsimp [S]; ring
    rw [hL, hS2]
    have hA : ∑ m ∈ Finset.range 17,
        (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m * ((1 - v) ^ 2 * l ^ 2) =
        ∑ i ∈ Finset.range 19, ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
          (if i ≤ 16 then ((18 - i : ℕ) : ℝ) * (((18 - i : ℕ) : ℝ) - 1) * k i * l ^ 2 else 0) / 306 := by
      have hpad : ∑ i ∈ Finset.range 19, ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
          (if i ≤ 16 then ((18 - i : ℕ) : ℝ) * (((18 - i : ℕ) : ℝ) - 1) * k i * l ^ 2 else 0) / 306 =
          ∑ m ∈ Finset.range 17, ((Nat.choose 18 m : ℝ) * (1 - v) ^ (18 - m) * v ^ m) *
          (((18 - m : ℕ) : ℝ) * (((18 - m : ℕ) : ℝ) - 1) * k m * l ^ 2) / 306 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.reduceLeDiff, ↓reduceIte, mul_zero, zero_div, add_zero]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm16 : m ≤ 16 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [hm16, ↓reduceIte]
      rw [hpad]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm16 : m ≤ 16 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hch : (Nat.choose 18 m : ℝ) * (((18 - m : ℕ) : ℝ) * (((18 - m : ℕ) : ℝ) - 1)) =
          306 * (Nat.choose 16 m : ℝ) := by
        have hnat : Nat.choose 18 m * ((18 - m) * (17 - m)) = 306 * Nat.choose 16 m :=
          (by decide : ∀ k < 17, Nat.choose 18 k * ((18 - k) * (17 - k)) = 306 * Nat.choose 16 k) m (Finset.mem_range.mp hm)
        have hsub : (((18 - m : ℕ) : ℝ) - 1) = ((17 - m : ℕ) : ℝ) := by
          have : (18 - m : ℕ) = (17 - m) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hsub]; exact_mod_cast hnat
      have hpow : (1 - v) ^ (18 - m) = (1 - v) ^ (16 - m) * (1 - v) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      calc (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m * ((1 - v) ^ 2 * l ^ 2)
          = (306 * (Nat.choose 16 m : ℝ)) * ((1 - v) ^ (16 - m) * (1 - v) ^ 2 * v ^ m * k m * l ^ 2) / 306 := by ring
        _ = ((Nat.choose 18 m : ℝ) * (((18 - m : ℕ) : ℝ) * (((18 - m : ℕ) : ℝ) - 1))) *
            ((1 - v) ^ (16 - m) * (1 - v) ^ 2 * v ^ m * k m * l ^ 2) / 306 := by rw [hch]
        _ = ((Nat.choose 18 m : ℝ) * ((1 - v) ^ (16 - m) * (1 - v) ^ 2) * v ^ m) *
            (((18 - m : ℕ) : ℝ) * (((18 - m : ℕ) : ℝ) - 1) * k m * l ^ 2) / 306 := by ring
    have hB : ∑ m ∈ Finset.range 17,
        (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m * (2 * (1 - v) * v * l * r) =
        ∑ i ∈ Finset.range 19, ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
          (if 1 ≤ i ∧ i ≤ 17 then 2 * (i : ℝ) * ((18 - i : ℕ) : ℝ) * k (i - 1) * l * r else 0) / 306 := by
      have hpad : ∑ i ∈ Finset.range 19, ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
          (if 1 ≤ i ∧ i ≤ 17 then 2 * (i : ℝ) * ((18 - i : ℕ) : ℝ) * k (i - 1) * l * r else 0) / 306 =
          ∑ m ∈ Finset.range 17, ((Nat.choose 18 (m + 1) : ℝ) * (1 - v) ^ (18 - (m + 1)) * v ^ (m + 1)) *
          (2 * ((m + 1 : ℕ) : ℝ) * ((18 - (m + 1) : ℕ) : ℝ) * k m * l * r) / 306 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.reduceLeDiff, and_false, false_and, ↓reduceIte, mul_zero, zero_div, add_zero]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm16 : m ≤ 16 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [hm16, and_self, ↓reduceIte, Nat.add_sub_cancel]
      rw [hpad]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm16 : m ≤ 16 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hch : (Nat.choose 18 (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * ((18 - (m + 1) : ℕ) : ℝ)) =
          306 * (Nat.choose 16 m : ℝ) := by
        have hnat : Nat.choose 18 (m + 1) * ((m + 1) * (17 - m)) = 306 * Nat.choose 16 m :=
          (by decide : ∀ k < 17, Nat.choose 18 (k + 1) * ((k + 1) * (17 - k)) = 306 * Nat.choose 16 k) m (Finset.mem_range.mp hm)
        have hsub : 18 - (m + 1) = 17 - m := by omega
        rw [hsub]; exact_mod_cast hnat
      have hpow1 : (1 - v) ^ (18 - (m + 1)) = (1 - v) ^ (16 - m) * (1 - v) := by
        have : 18 - (m + 1) = (16 - m) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow1, pow_succ]
      calc (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m * (2 * (1 - v) * v * l * r)
          = (306 * (Nat.choose 16 m : ℝ)) * (2 * (1 - v) ^ (16 - m) * (1 - v) * v ^ m * v * k m * l * r) / 306 := by ring
        _ = ((Nat.choose 18 (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * ((18 - (m + 1) : ℕ) : ℝ))) *
            (2 * (1 - v) ^ (16 - m) * (1 - v) * v ^ m * v * k m * l * r) / 306 := by rw [hch]
        _ = ((Nat.choose 18 (m + 1) : ℝ) * ((1 - v) ^ (16 - m) * (1 - v)) * (v ^ m * v)) *
            (2 * ((m + 1 : ℕ) : ℝ) * ((18 - (m + 1) : ℕ) : ℝ) * k m * l * r) / 306 := by ring
    have hC : ∑ m ∈ Finset.range 17,
        (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m * (v ^ 2 * r ^ 2) =
        ∑ i ∈ Finset.range 19, ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
          (if 2 ≤ i then (i : ℝ) * ((i : ℝ) - 1) * k (i - 2) * r ^ 2 else 0) / 306 := by
      have hpad : ∑ i ∈ Finset.range 19, ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
          (if 2 ≤ i then (i : ℝ) * ((i : ℝ) - 1) * k (i - 2) * r ^ 2 else 0) / 306 =
          ∑ m ∈ Finset.range 17, ((Nat.choose 18 (m + 2) : ℝ) * (1 - v) ^ (18 - (m + 2)) * v ^ (m + 2)) *
          (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * k m * r ^ 2) / 306 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.reduceLeDiff, ↓reduceIte, mul_zero, zero_div, add_zero, zero_add]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsub2 : m + 1 + 1 - 2 = m := by omega
        have hadd2 : m + 1 + 1 = m + 2 := by omega
        rw [hsub2, hadd2]
      rw [hpad]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm16 : m ≤ 16 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hch : (Nat.choose 18 (m + 2) : ℝ) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) =
          306 * (Nat.choose 16 m : ℝ) := by
        have hnat : Nat.choose 18 (m + 2) * ((m + 2) * (m + 1)) = 306 * Nat.choose 16 m :=
          (by decide : ∀ k < 17, Nat.choose 18 (k + 2) * ((k + 2) * (k + 1)) = 306 * Nat.choose 16 k) m (Finset.mem_range.mp hm)
        have hsub : (((m + 2 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hsub]; exact_mod_cast hnat
      have hsub : 18 - (m + 2) = 16 - m := by omega
      have hpow : v ^ (m + 2) = v ^ m * v ^ 2 := by rw [pow_add]
      rw [hsub, hpow]
      calc (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m * (v ^ 2 * r ^ 2)
          = (306 * (Nat.choose 16 m : ℝ)) * ((1 - v) ^ (16 - m) * (v ^ m * v ^ 2) * k m * r ^ 2) / 306 := by ring
        _ = ((Nat.choose 18 (m + 2) : ℝ) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) *
            ((1 - v) ^ (16 - m) * (v ^ m * v ^ 2) * k m * r ^ 2) / 306 := by rw [hch]
        _ = ((Nat.choose 18 (m + 2) : ℝ) * (1 - v) ^ (16 - m) * (v ^ m * v ^ 2)) *
            (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * k m * r ^ 2) / 306 := by ring
    have hmul : (∑ m ∈ Finset.range 17, (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m) *
        ((1 - v) ^ 2 * l ^ 2 + 2 * (1 - v) * v * l * r + v ^ 2 * r ^ 2) =
        (∑ m ∈ Finset.range 17, (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m * ((1 - v) ^ 2 * l ^ 2)) +
        (∑ m ∈ Finset.range 17, (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m * (2 * (1 - v) * v * l * r)) +
        (∑ m ∈ Finset.range 17, (Nat.choose 16 m : ℝ) * (1 - v) ^ (16 - m) * v ^ m * k m * (v ^ 2 * r ^ 2)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hmul, hA, hB, hC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  calc Ffn c A_v B_v b_v S
      = c * 1 + A_v * S + Lfn B_v b_v S * S ^ 2 / 4 := by dsimp [Ffn]; ring
    _ = c * (∑ i ∈ Finset.range 19, (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) +
        A_v * (∑ i ∈ Finset.range 19, ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
          (((18 - i : ℕ) : ℝ) * l + (i : ℝ) * r) / 18) +
        ∑ i ∈ Finset.range 19, ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) *
          ((if i ≤ 16 then ((18 - i : ℕ) : ℝ) * (((18 - i : ℕ) : ℝ) - 1) * k i * l ^ 2 else 0) +
           (if 1 ≤ i ∧ i ≤ 17 then 2 * (i : ℝ) * ((18 - i : ℕ) : ℝ) * k (i - 1) * l * r else 0) +
           (if 2 ≤ i then (i : ℝ) * ((i : ℝ) - 1) * k (i - 2) * r ^ 2 else 0)) / 1224 := by
        rw [h1, hlin, hLS2]
    _ = ∑ i ∈ Finset.range 19, ((Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i) * f i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp [f]; ring

private lemma inv_Lfn_le_chord {B_v b_v l r v : ℝ} (hB : 0 < B_v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hpl : 0 < 1 + b_v * l / 16) (hpr : 0 < 1 + b_v * r / 16) :
    1 / Lfn B_v b_v ((1 - v) * l + v * r) ≤
      (1 - v) * (1 / Lfn B_v b_v l) + v * (1 / Lfn B_v b_v r) := by
  set xl := 1 + b_v * l / 16
  set xr := 1 + b_v * r / 16
  have hS : 1 + b_v * ((1 - v) * l + v * r) / 16 = (1 - v) * xl + v * xr := by
    dsimp [xl, xr]; ring
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => (x ^ 16)⁻¹) := by
    let f : ℝ → ℝ := fun y => (y ^ 16)⁻¹
    let f' : ℝ → ℝ := fun y => -16 * (y ^ 17)⁻¹
    have hd1 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x := by
      intro x hx
      have hxne : x ≠ 0 := ne_of_gt hx
      have h := (hasDerivAt_pow 16 x).inv (pow_ne_zero 16 hxne)
      have hfun : f = (fun y => (y ^ 16)⁻¹) := rfl
      have hder : f' x = -((16 : ℕ) * x ^ (16 - 1)) / (x ^ 16) ^ 2 := by dsimp [f']; field_simp [hxne]
      rw [hfun, hder]; exact h
    have hf'_mono : MonotoneOn f' (Set.Ioi 0) := by
      intro x hx y hy hxy
      dsimp [f']
      have hpow : x ^ 17 ≤ y ^ 17 := pow_le_pow_left₀ (le_of_lt hx) hxy 17
      have hinv : (y ^ 17)⁻¹ ≤ (x ^ 17)⁻¹ := inv_anti₀ (pow_pos hx 17) hpow
      linarith
    have htan : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), f x + f' x * (y - x) ≤ f y := by
      intro x hx y hy
      let g : ℝ → ℝ := fun t => f t - f x - f' x * (t - x)
      have hdg : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (f' t - f' x) t := fun t ht => by
        have h := ((hd1 t ht).sub (hasDerivAt_const t (f x))).sub (((hasDerivAt_id t).sub (hasDerivAt_const t x)).const_mul (f' x))
        have hfun : g = (f - fun _ : ℝ => f x) - fun y : ℝ => f' x * ((id - fun _ : ℝ => x : ℝ → ℝ) y) := by
          funext s; simp only [g, Pi.sub_apply, id_eq]
        have hder : f' t - f' x = f' t - 0 - f' x * (1 - 0) := by ring
        rw [hfun, hder]; exact h
      have hg0 : g x = 0 := by dsimp [g]; ring
      have hg_nn : 0 ≤ g y := by
        rcases le_total x y with hxy | hyx
        · have hsub : Set.Icc x y ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hx ht.1
          have hm : MonotoneOn g (Set.Icc x y) :=
            monotoneOn_of_deriv_nonneg (convex_Icc x y)
              (fun t ht => (hdg t (hsub ht)).continuousAt.continuousWithinAt)
              (fun t ht => (hdg t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
              (fun t ht => by
                have ht' := interior_subset ht
                rw [(hdg t (hsub ht')).deriv]
                exact sub_nonneg.mpr (hf'_mono hx (hsub ht') ht'.1))
          simpa [hg0] using hm (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
        · have hsub : Set.Icc y x ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hy ht.1
          have ha : AntitoneOn g (Set.Icc y x) :=
            antitoneOn_of_deriv_nonpos (convex_Icc y x)
              (fun t ht => (hdg t (hsub ht)).continuousAt.continuousWithinAt)
              (fun t ht => (hdg t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
              (fun t ht => by
                have ht' := interior_subset ht
                rw [(hdg t (hsub ht')).deriv]
                exact sub_nonpos.mpr (hf'_mono (hsub ht') hx ht'.2))
          simpa [hg0] using ha (Set.left_mem_Icc.mpr hyx) (Set.right_mem_Icc.mpr hyx) hyx
      dsimp [g] at hg_nn; linarith
    refine ⟨convex_Ioi 0, fun a ha b hb t1 t2 ht1 ht2 ht12 => ?_⟩
    set m := t1 * a + t2 * b
    have hm_pos : m ∈ Set.Ioi (0 : ℝ) := by
      have ha0 : 0 < a := ha
      have hb0 : 0 < b := hb
      rcases eq_or_lt_of_le ht1 with rfl | h1
      · dsimp [m]; change 0 < 0 * a + t2 * b; nlinarith
      · dsimp [m]; change 0 < t1 * a + t2 * b; nlinarith
    have ha' := htan m hm_pos a ha
    have hb' := htan m hm_pos b hb
    have hcomb : t1 * (a - m) + t2 * (b - m) = 0 := by
      have h1 : t1 * (a - m) + t2 * (b - m) = (1 - (t1 + t2)) * m := by dsimp [m]; ring
      rw [ht12] at h1; linarith
    simp only [smul_eq_mul]
    calc f m = (t1 + t2) * f m + f' m * (t1 * (a - m) + t2 * (b - m)) := by rw [ht12, hcomb]; ring
      _ = t1 * (f m + f' m * (a - m)) + t2 * (f m + f' m * (b - m)) := by ring
      _ ≤ t1 * f a + t2 * f b := by nlinarith
  have hmem := hconv.2 hpl hpr (sub_nonneg.mpr hv1) hv0 (by ring)
  simp only [smul_eq_mul] at hmem
  rw [Lfn, Lfn, Lfn, hS]
  have hmul := mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr (le_of_lt hB))
  calc 1 / (B_v * ((1 - v) * xl + v * xr) ^ 16)
      = B_v⁻¹ * (((1 - v) * xl + v * xr) ^ 16)⁻¹ := by rw [one_div, mul_inv]
    _ ≤ B_v⁻¹ * ((1 - v) * (xl ^ 16)⁻¹ + v * (xr ^ 16)⁻¹) := hmul
    _ = (1 - v) * (1 / (B_v * xl ^ 16)) + v * (1 / (B_v * xr ^ 16)) := by
        rw [one_div, one_div, mul_inv, mul_inv]; ring

private theorem checkStrip2_sound (P : Schur2Params) (st : Strip2)
    (hM : 0 < P.M) (hBN : 0 < P.BN) (hthD : 0 < P.thD) (htD : 0 < P.tD)
    (hhD : 0 < P.hD) (hhN : 0 < P.hN)
    (hchk : checkStrip2 P st = true) :
    let th : ℝ := (P.thN : ℝ) / P.thD
    let t_v : ℝ := (P.tN : ℝ) / P.tD
    let h_v : ℝ := (P.hN : ℝ) / P.hD
    let A_v : ℝ := (P.AN : ℝ) / P.M
    let B_v : ℝ := (P.BN : ℝ) / P.M
    let b_v : ℝ := (P.bN : ℝ) / P.M
    let c : ℝ := (P.CcertN : ℝ) / P.M
    let l : ℝ := (st.lN : ℝ) / st.dLR
    let r : ℝ := (st.rN : ℝ) / st.dLR
    ∀ S Z : ℝ, l ≤ S → S ≤ r →
      Ffn c A_v B_v b_v S - Lfn B_v b_v S * Z ^ 2 ≤
        Real.exp (((1 + th) / 2) * S + (1 - th) * Z) ∧
      Ffn c A_v B_v b_v S - Lfn B_v b_v S * Z ^ 2 ≤
        h_v * Real.exp (t_v * S) := by
  intro th t_v h_v A_v B_v b_v c l r S Z hSl hSr
  have hdLR : 0 < st.dLR := by
    unfold checkStrip2 at hchk
    by_contra hle; push Not at hle
    have : (!(0 < st.dLR && st.lN < st.rN)) = true := by simp [not_lt.mpr hle]
    simp [this] at hchk
  have hlrI : st.lN < st.rN := by
    unfold checkStrip2 at hchk
    by_contra hle; push Not at hle
    have : (!(0 < st.dLR && st.lN < st.rN)) = true := by simp [not_lt.mpr hle]
    simp [this] at hchk
  have hdLRR : (0 : ℝ) < st.dLR := by exact_mod_cast hdLR
  have hMR : (0 : ℝ) < P.M := by exact_mod_cast hM
  have hBNR : (0 : ℝ) < P.BN := by exact_mod_cast hBN
  have hthDR : (0 : ℝ) < P.thD := by exact_mod_cast hthD
  have htDR : (0 : ℝ) < P.tD := by exact_mod_cast htD
  have hhDR : (0 : ℝ) < P.hD := by exact_mod_cast hhD
  have hhNR : (0 : ℝ) < P.hN := by exact_mod_cast hhN
  have hBpos : 0 < B_v := div_pos hBNR hMR
  have hhpos : 0 < h_v := div_pos hhNR hhDR
  have hlt_lr : l < r := div_lt_div_of_pos_right (by exact_mod_cast hlrI) hdLRR
  set v : ℝ := (S - l) / (r - l)
  have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.mpr hSl) (le_of_lt (sub_pos.mpr hlt_lr))
  have hv1 : v ≤ 1 := (div_le_one (sub_pos.mpr hlt_lr)).mpr (sub_le_sub_right hSr l)
  have hS_eq : S = (1 - v) * l + v * r := by
    dsimp [v]; field_simp [ne_of_gt (sub_pos.mpr hlt_lr)]; ring
  have hLnonneg : 0 ≤ Lfn B_v b_v S := by
    dsimp [Lfn]; exact mul_nonneg (le_of_lt hBpos) (Even.pow_nonneg ⟨8, rfl⟩ _)
  set pden : ℤ := 16 * P.M * st.dLR
  have hpden_pos : 0 < pden := by positivity
  set fden : ℤ := 1224 * P.M * (st.dLR * st.dLR) * pden ^ 16
  have hfden_pos : 0 < fden := by positivity
  have hfdenR : (0 : ℝ) < fden := by exact_mod_cast hfden_pos
  have hpl_cast : (1 + b_v * l / 16 : ℝ) = ((pden + P.bN * st.lN : ℤ) : ℝ) / (pden : ℝ) := by
    dsimp [b_v, l, pden]; push_cast; field_simp [ne_of_gt hMR, ne_of_gt hdLRR]
  have hpr_cast : (1 + b_v * r / 16 : ℝ) = ((pden + P.bN * st.rN : ℤ) : ℝ) / (pden : ℝ) := by
    dsimp [b_v, r, pden]; push_cast; field_simp [ne_of_gt hMR, ne_of_gt hdLRR]
  have hbern_cast : ∀ i : ℕ, i ≤ 18 →
      (bernNum2 P st.lN st.rN st.dLR i : ℝ) / (fden : ℝ) =
      c + A_v * (((18 - i : ℕ) : ℝ) * l + (i : ℝ) * r) / 18 +
        ((if i ≤ 16 then ((18 - i : ℕ) : ℝ) * (((18 - i : ℕ) : ℝ) - 1) *
            (B_v * (1 + b_v * l / 16) ^ (16 - i) * (1 + b_v * r / 16) ^ i) * l ^ 2 else 0) +
         (if 1 ≤ i ∧ i ≤ 17 then 2 * (i : ℝ) * ((18 - i : ℕ) : ℝ) *
            (B_v * (1 + b_v * l / 16) ^ (16 - (i - 1)) * (1 + b_v * r / 16) ^ (i - 1)) * l * r else 0) +
         (if 2 ≤ i then (i : ℝ) * ((i : ℝ) - 1) *
            (B_v * (1 + b_v * l / 16) ^ (16 - (i - 2)) * (1 + b_v * r / 16) ^ (i - 2)) * r ^ 2 else 0)) / 1224 := by
    intro i hi18
    have hk_eq : ∀ m : ℕ, m ≤ 16 →
        B_v * (1 + b_v * l / 16) ^ (16 - m) * (1 + b_v * r / 16) ^ m =
        ((P.BN * (pden + P.bN * st.lN) ^ (16 - m) * (pden + P.bN * st.rN) ^ m : ℤ) : ℝ) /
          ((P.M : ℝ) * (pden : ℝ) ^ 16) := by
      intro m hm
      rw [hpl_cast, hpr_cast, div_pow, div_pow]
      have hp16 : (pden : ℝ) ^ (16 - m) * (pden : ℝ) ^ m = (pden : ℝ) ^ 16 := by
        rw [← pow_add, Nat.sub_add_cancel hm]
      dsimp [B_v]; push_cast
      calc ((P.BN : ℝ) / P.M) * (((pden + P.bN * st.lN : ℝ) ^ (16 - m)) / (pden : ℝ) ^ (16 - m)) *
            (((pden + P.bN * st.rN : ℝ) ^ m) / (pden : ℝ) ^ m)
          = (P.BN : ℝ) * (pden + P.bN * st.lN : ℝ) ^ (16 - m) * (pden + P.bN * st.rN : ℝ) ^ m /
            ((P.M : ℝ) * ((pden : ℝ) ^ (16 - m) * (pden : ℝ) ^ m)) := by ring
        _ = _ := by rw [hp16]
    dsimp only [bernNum2]
    have hnep : (pden : ℝ) ≠ 0 := by positivity
    have hneM : (P.M : ℝ) ≠ 0 := ne_of_gt hMR
    have hned : (st.dLR : ℝ) ≠ 0 := ne_of_gt hdLRR
    have ht0 : ((if i ≤ 16 then ((18 - i : ℕ) : ℤ) * (((18 - i : ℕ) : ℤ) - 1) *
          (P.BN * (pden + P.bN * st.lN) ^ (16 - i) * (pden + P.bN * st.rN) ^ i) * st.lN * st.lN else 0 : ℤ) : ℝ) / (fden : ℝ) =
        (if i ≤ 16 then ((18 - i : ℕ) : ℝ) * (((18 - i : ℕ) : ℝ) - 1) *
          (B_v * (1 + b_v * l / 16) ^ (16 - i) * (1 + b_v * r / 16) ^ i) * l ^ 2 else 0) / 1224 := by
      split_ifs with h
      · rw [hk_eq i h]; dsimp [fden, l]; push_cast; field_simp [hneM, hned, hnep]
      · simp
    have ht1 : ((if 1 ≤ i ∧ i ≤ 17 then 2 * ((i : ℕ) : ℤ) * ((18 - i : ℕ) : ℤ) *
          (P.BN * (pden + P.bN * st.lN) ^ (16 - (i - 1)) * (pden + P.bN * st.rN) ^ (i - 1)) * st.lN * st.rN else 0 : ℤ) : ℝ) / (fden : ℝ) =
        (if 1 ≤ i ∧ i ≤ 17 then 2 * (i : ℝ) * ((18 - i : ℕ) : ℝ) *
          (B_v * (1 + b_v * l / 16) ^ (16 - (i - 1)) * (1 + b_v * r / 16) ^ (i - 1)) * l * r else 0) / 1224 := by
      split_ifs with h
      · rw [hk_eq (i - 1) (by omega)]; dsimp [fden, l, r]; push_cast; field_simp [hneM, hned, hnep]
      · simp
    have ht2 : ((if 2 ≤ i then ((i : ℕ) : ℤ) * (((i : ℕ) : ℤ) - 1) *
          (P.BN * (pden + P.bN * st.lN) ^ (16 - (i - 2)) * (pden + P.bN * st.rN) ^ (i - 2)) * st.rN * st.rN else 0 : ℤ) : ℝ) / (fden : ℝ) =
        (if 2 ≤ i then (i : ℝ) * ((i : ℝ) - 1) *
          (B_v * (1 + b_v * l / 16) ^ (16 - (i - 2)) * (1 + b_v * r / 16) ^ (i - 2)) * r ^ 2 else 0) / 1224 := by
      split_ifs with h
      · rw [hk_eq (i - 2) (by omega)]; dsimp [fden, r]; push_cast; field_simp [hneM, hned, hnep]
      · simp
    push_cast at ht0 ht1 ht2 ⊢
    dsimp [pden] at ht0 ht1 ht2
    push_cast at ht0 ht1 ht2
    rw [add_div, add_div, add_div, add_div]
    have hCterm : (P.CcertN : ℝ) * 1224 * ((st.dLR : ℝ) * (st.dLR : ℝ)) * (16 * (P.M : ℝ) * (st.dLR : ℝ)) ^ 16 / (fden : ℝ) = c := by
      dsimp [fden, pden, c]; push_cast; field_simp [hneM, hned, hnep]
    have hAterm : (P.AN : ℝ) * (((18 - i : ℕ) : ℝ) * (st.lN : ℝ) + (i : ℝ) * (st.rN : ℝ)) * 68 *
        (st.dLR : ℝ) * (16 * (P.M : ℝ) * (st.dLR : ℝ)) ^ 16 / (fden : ℝ) =
        A_v * (((18 - i : ℕ) : ℝ) * l + (i : ℝ) * r) / 18 := by
      dsimp [fden, pden, A_v, l, r]; push_cast; field_simp [hneM, hned, hnep]; ring
    rw [hCterm, hAterm]
    linarith [ht0, ht1, ht2]
  have hF_exp := Ffn_bernstein_eq c A_v B_v b_v l r v
  rw [← hS_eq] at hF_exp
  have hbw_nonneg : ∀ i, 0 ≤ (Nat.choose 18 i : ℝ) * (1 - v) ^ (18 - i) * v ^ i := fun i => by
    have : 0 ≤ 1 - v := sub_nonneg.mpr hv1
    positivity
  cases hkind : st.isBern
  ·
    have hall : ∀ i ∈ Finset.range 19, bernNum2 P st.lN st.rN st.dLR i < 0 := by
      unfold checkStrip2 at hchk
      have hcond : (0 < st.dLR && st.lN < st.rN) = true := by simp [hdLR, hlrI]
      simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkind, Bool.not_false,
        List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
      intro i hi; exact hchk i (Finset.mem_range.mp hi)
    have hF_le0 : Ffn c A_v B_v b_v S ≤ 0 := by
      rw [hF_exp]
      refine Finset.sum_nonpos fun i hi => ?_
      have hneg : (bernNum2 P st.lN st.rN st.dLR i : ℝ) / (fden : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt (hall i hi)) (le_of_lt hfdenR)
      dsimp only
      rw [← hbern_cast i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      exact mul_nonpos_of_nonneg_of_nonpos (hbw_nonneg i) hneg
    have hLZ : 0 ≤ Lfn B_v b_v S * Z ^ 2 := mul_nonneg hLnonneg (sq_nonneg Z)
    constructor
    · linarith [Real.exp_pos (((1 + th) / 2) * S + (1 - th) * Z)]
    · linarith [mul_nonneg (le_of_lt hhpos) (le_of_lt (Real.exp_pos (t_v * S)))]
  ·
    unfold checkStrip2 at hchk
    have hcond1 : (0 < st.dLR && st.lN < st.rN) = true := by simp [hdLR, hlrI]
    simp only [hcond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkind, withInt_eq] at hchk
    set plN : ℤ := pden + P.bN * st.lN
    set prN : ℤ := pden + P.bN * st.rN
    have hplN : 0 < plN := by
      by_contra hle; push Not at hle
      have : (!(0 < plN && 0 < prN && 0 < st.uD)) = true := by simp [not_lt.mpr hle]
      simp [pden, plN, prN, this] at hchk
    have hprN : 0 < prN := by
      by_contra hle; push Not at hle
      have : (!(0 < plN && 0 < prN && 0 < st.uD)) = true := by simp [not_lt.mpr hle]
      simp [pden, plN, prN, this] at hchk
    have huD : 0 < st.uD := by
      by_contra hle; push Not at hle
      have : (!(0 < plN && 0 < prN && 0 < st.uD)) = true := by simp [not_lt.mpr hle]
      simp [pden, plN, prN, this] at hchk
    have hcond2 : (0 < plN && 0 < prN && 0 < st.uD) = true := by simp [hplN, hprN, huD]
    simp only [pden, plN, prN, hcond2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    set eta : ℤ := expLB st.uN st.uD 12 DBOX
    have heta : 0 < eta := by
      by_contra hle; push Not at hle
      have hfalse : decide (0 < eta) = false := decide_eq_false (not_lt.mpr hle)
      simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
    have hcond3 : decide (0 < eta) = true := decide_eq_true heta
    simp only [hcond3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    set etaP : ℤ := expLB (P.tN * (st.lN + st.rN)) (2 * P.tD * st.dLR) 12 DBOX
    have hetaP : 0 < etaP := by
      by_contra hle; push Not at hle
      have hfalse : decide (0 < etaP) = false := decide_eq_false (not_lt.mpr hle)
      simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
    have hcond4 : decide (0 < etaP) = true := decide_eq_true hetaP
    simp only [hcond4, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hDBOX : (0 : ℤ) < DBOX := by unfold DBOX; positivity
    have hDBOXR : (0 : ℝ) < DBOX := by exact_mod_cast hDBOX
    have huDR : (0 : ℝ) < st.uD := by exact_mod_cast huD
    have hplR : 0 < 1 + b_v * l / 16 := by rw [hpl_cast]; exact div_pos (by exact_mod_cast hplN) (by positivity)
    have hprR : 0 < 1 + b_v * r / 16 := by rw [hpr_cast]; exact div_pos (by exact_mod_cast hprN) (by positivity)
    have hLSpos : 0 < Lfn B_v b_v S := by
      rw [hS_eq, Lfn]
      have harg : 0 < 1 + b_v * ((1 - v) * l + v * r) / 16 := by
        have : 1 + b_v * ((1 - v) * l + v * r) / 16 = (1 - v) * (1 + b_v * l / 16) + v * (1 + b_v * r / 16) := by ring
        rw [this]
        rcases eq_or_lt_of_le hv0 with hvz | hvp
        · rw [← hvz]; linarith only [hplR]
        · nlinarith only [hv1, hvp, hplR, hprR]
      positivity
    set etaR : ℝ := (eta : ℝ) / DBOX
    have hetaR_pos : 0 < etaR := div_pos (by exact_mod_cast heta) hDBOXR
    have hetaR_le : etaR ≤ Real.exp ((st.uN : ℝ) / st.uD) :=
      expLB_div_le_exp st.uN st.uD 12 DBOX huD hDBOX
    set q : ℝ := (1 + th) / 2
    set d : ℝ := 1 - th
    set a0Act : ℝ := etaR * (1 + q * l - (st.uN : ℝ) / st.uD) - (etaR * d) ^ 2 / (4 * Lfn B_v b_v l)
    set a1Act : ℝ := etaR * (1 + q * r - (st.uN : ℝ) / st.uD) - (etaR * d) ^ 2 / (4 * Lfn B_v b_v r)
    set etaPR : ℝ := (etaP : ℝ) / DBOX
    have hetaPR_pos : 0 < etaPR := div_pos (by exact_mod_cast hetaP) hDBOXR
    have hetaPR_le : etaPR ≤ Real.exp (t_v * ((l + r) / 2)) := by
      have harg : ((P.tN * (st.lN + st.rN) : ℤ) : ℝ) / ((2 * P.tD * st.dLR : ℤ) : ℝ) = t_v * ((l + r) / 2) := by
        dsimp [t_v, l, r]; push_cast; field_simp [ne_of_gt htDR, ne_of_gt hdLRR]
      rw [← harg]
      exact expLB_div_le_exp (P.tN * (st.lN + st.rN)) (2 * P.tD * st.dLR) 12 DBOX (by positivity) hDBOX
    set a0Pas : ℝ := h_v * etaPR * (1 + t_v * (l - (l + r) / 2))
    set a1Pas : ℝ := h_v * etaPR * (1 + t_v * (r - (l + r) / 2))
    set comActDen : ℤ := 4 * DBOX * DBOX * (2 * P.thD) * P.thD * P.thD * st.dLR * st.uD * P.BN * (plN ^ 16) * (prN ^ 16)
    have hcomActDen_pos : 0 < comActDen := by positivity
    have hcomActDenR : (0 : ℝ) < comActDen := by exact_mod_cast hcomActDen_pos
    set comPasDen : ℤ := P.hD * DBOX * (2 * P.tD * st.dLR)
    have hcomPasDen_pos : 0 < comPasDen := by positivity
    have hcomPasDenR : (0 : ℝ) < comPasDen := by exact_mod_cast hcomPasDen_pos
    have ha0Act_eq : (((eta * ((2 * P.thD) * st.dLR * st.uD + (P.thD + P.thN) * st.lN * st.uD - st.uN * (2 * P.thD) * st.dLR) *
        (4 * DBOX * P.thD * P.thD * P.BN * (plN ^ 16) * (prN ^ 16)) -
        eta * eta * (P.thD - P.thN) * (P.thD - P.thN) * P.M * (pden ^ 16) * ((2 * P.thD) * st.dLR * st.uD * (prN ^ 16)) : ℤ) : ℝ) /
        (comActDen : ℝ)) = a0Act := by
      dsimp [a0Act, etaR, q, d, th, l, Lfn, B_v, comActDen]
      rw [hpl_cast, div_pow]
      push_cast
      have hne_pl : (plN : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hplN
      have hne_pr : (prN : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hprN
      have hne_pden : (pden : ℝ) ≠ 0 := by positivity
      field_simp [ne_of_gt hDBOXR, ne_of_gt hthDR, ne_of_gt hdLRR, ne_of_gt huDR,
        ne_of_gt hBNR, ne_of_gt hMR, hne_pl, hne_pr, hne_pden]
    have ha1Act_eq : (((eta * ((2 * P.thD) * st.dLR * st.uD + (P.thD + P.thN) * st.rN * st.uD - st.uN * (2 * P.thD) * st.dLR) *
        (4 * DBOX * P.thD * P.thD * P.BN * (plN ^ 16) * (prN ^ 16)) -
        eta * eta * (P.thD - P.thN) * (P.thD - P.thN) * P.M * (pden ^ 16) * ((2 * P.thD) * st.dLR * st.uD * (plN ^ 16)) : ℤ) : ℝ) /
        (comActDen : ℝ)) = a1Act := by
      dsimp [a1Act, etaR, q, d, th, r, Lfn, B_v, comActDen]
      rw [hpr_cast, div_pow]
      push_cast
      have hne_pl : (plN : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hplN
      have hne_pr : (prN : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hprN
      have hne_pden : (pden : ℝ) ≠ 0 := by positivity
      field_simp [ne_of_gt hDBOXR, ne_of_gt hthDR, ne_of_gt hdLRR, ne_of_gt huDR,
        ne_of_gt hBNR, ne_of_gt hMR, hne_pl, hne_pr, hne_pden]
    have ha0Pas_eq : (((P.hN * etaP * (2 * P.tD * st.dLR + P.tN * (st.lN - st.rN)) : ℤ) : ℝ) / (comPasDen : ℝ)) = a0Pas := by
      dsimp [a0Pas, h_v, etaPR, t_v, l, r, comPasDen]
      push_cast; field_simp [ne_of_gt hhDR, ne_of_gt hDBOXR, ne_of_gt htDR, ne_of_gt hdLRR]; ring
    have ha1Pas_eq : (((P.hN * etaP * (2 * P.tD * st.dLR + P.tN * (st.rN - st.lN)) : ℤ) : ℝ) / (comPasDen : ℝ)) = a1Pas := by
      dsimp [a1Pas, h_v, etaPR, t_v, l, r, comPasDen]
      push_cast; field_simp [ne_of_gt hhDR, ne_of_gt hDBOXR, ne_of_gt htDR, ne_of_gt hdLRR]; ring
    have hF_le_act : Ffn c A_v B_v b_v S ≤ (1 - v) * a0Act + v * a1Act := by
      rw [hF_exp, ← bernstein18_linear a0Act a1Act v]
      refine Finset.sum_le_sum fun i hi => ?_
      dsimp only
      rw [← hbern_cast i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      have hle_coef : (bernNum2 P st.lN st.rN st.dLR i : ℝ) / (fden : ℝ) ≤
          (((18 - i : ℕ) : ℝ) * a0Act + (i : ℝ) * a1Act) / 18 := by
        have hI := (hchk i (Finset.mem_range.mp hi)).1
        have hR : (18 : ℝ) * (bernNum2 P st.lN st.rN st.dLR i : ℝ) * (comActDen : ℝ) <
            (((18 - i : ℕ) : ℝ) * (a0Act * (comActDen : ℝ)) + (i : ℝ) * (a1Act * (comActDen : ℝ))) * (fden : ℝ) := by
          rw [← ha0Act_eq, ← ha1Act_eq]
          rw [div_mul_cancel₀ _ (ne_of_gt hcomActDenR), div_mul_cancel₀ _ (ne_of_gt hcomActDenR)]
          exact_mod_cast hI
        rw [div_le_div_iff₀ hfdenR (by norm_num : (0 : ℝ) < 18)]
        nlinarith only [hR, hcomActDenR]
      have hmul := mul_le_mul_of_nonneg_left hle_coef (hbw_nonneg i)
      simpa [mul_div_assoc] using hmul
    have hF_le_pas : Ffn c A_v B_v b_v S ≤ (1 - v) * a0Pas + v * a1Pas := by
      rw [hF_exp, ← bernstein18_linear a0Pas a1Pas v]
      refine Finset.sum_le_sum fun i hi => ?_
      dsimp only
      rw [← hbern_cast i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      have hle_coef : (bernNum2 P st.lN st.rN st.dLR i : ℝ) / (fden : ℝ) ≤
          (((18 - i : ℕ) : ℝ) * a0Pas + (i : ℝ) * a1Pas) / 18 := by
        have hI := (hchk i (Finset.mem_range.mp hi)).2
        have hR : (18 : ℝ) * (bernNum2 P st.lN st.rN st.dLR i : ℝ) * (comPasDen : ℝ) <
            (((18 - i : ℕ) : ℝ) * (a0Pas * (comPasDen : ℝ)) + (i : ℝ) * (a1Pas * (comPasDen : ℝ))) * (fden : ℝ) := by
          rw [← ha0Pas_eq, ← ha1Pas_eq]
          rw [div_mul_cancel₀ _ (ne_of_gt hcomPasDenR), div_mul_cancel₀ _ (ne_of_gt hcomPasDenR)]
          exact_mod_cast hI
        rw [div_le_div_iff₀ hfdenR (by norm_num : (0 : ℝ) < 18)]
        nlinarith only [hR, hcomPasDenR]
      have hmul := mul_le_mul_of_nonneg_left hle_coef (hbw_nonneg i)
      simpa [mul_div_assoc] using hmul
    clear hchk hcond1 hcond2 hcond3 hcond4
    constructor
    ·
      have hchord := inv_Lfn_le_chord hBpos hv0 hv1 hplR hprR
      rw [← hS_eq] at hchord
      have hconc : (1 - v) * a0Act + v * a1Act ≤
          etaR * (1 + q * S - (st.uN : ℝ) / st.uD) - (etaR * d) ^ 2 / (4 * Lfn B_v b_v S) := by
        have hsplit : (1 - v) * a0Act + v * a1Act =
            ((1 - v) * (etaR * (1 + q * l - (st.uN : ℝ) / st.uD)) +
             v * (etaR * (1 + q * r - (st.uN : ℝ) / st.uD))) -
            (etaR * d) ^ 2 / 4 * ((1 - v) * (1 / Lfn B_v b_v l) + v * (1 / Lfn B_v b_v r)) := by
          dsimp [a0Act, a1Act]; ring
        have hlin_S : (1 - v) * (etaR * (1 + q * l - (st.uN : ℝ) / st.uD)) +
            v * (etaR * (1 + q * r - (st.uN : ℝ) / st.uD)) =
            etaR * (1 + q * S - (st.uN : ℝ) / st.uD) := by rw [hS_eq]; ring
        have hquad : (etaR * d) ^ 2 / 4 * (1 / Lfn B_v b_v S) ≤
            (etaR * d) ^ 2 / 4 * ((1 - v) * (1 / Lfn B_v b_v l) + v * (1 / Lfn B_v b_v r)) :=
          mul_le_mul_of_nonneg_left hchord (by positivity)
        have hrewS : (etaR * d) ^ 2 / 4 * (1 / Lfn B_v b_v S) = (etaR * d) ^ 2 / (4 * Lfn B_v b_v S) := by ring
        rw [hsplit, hlin_S]; linarith only [hquad, hrewS]
      have hsq : etaR * (1 + q * S - (st.uN : ℝ) / st.uD) - (etaR * d) ^ 2 / (4 * Lfn B_v b_v S) ≤
          etaR * (1 + (q * S + d * Z) - (st.uN : ℝ) / st.uD) + Lfn B_v b_v S * Z ^ 2 := by
        have hcomp : Lfn B_v b_v S * Z ^ 2 + etaR * d * Z + (etaR * d) ^ 2 / (4 * Lfn B_v b_v S) =
            Lfn B_v b_v S * (Z + etaR * d / (2 * Lfn B_v b_v S)) ^ 2 := by
          field_simp [ne_of_gt hLSpos]; ring
        have hnn : 0 ≤ Lfn B_v b_v S * (Z + etaR * d / (2 * Lfn B_v b_v S)) ^ 2 := by positivity
        linarith only [hcomp, hnn]
      have hexp := tangent_lb_exp (le_of_lt hetaR_pos) hetaR_le (q * S + d * Z)
      linarith only [hF_le_act, hconc, hsq, hexp]
    ·
      have hpas_eq : (1 - v) * a0Pas + v * a1Pas = h_v * etaPR * (1 + t_v * (S - (l + r) / 2)) := by
        dsimp [a0Pas, a1Pas]; rw [hS_eq]; ring
      have hexp := tangent_lb_exp (le_of_lt hetaPR_pos) hetaPR_le (t_v * S)
      have harg_eq : 1 + t_v * S - t_v * ((l + r) / 2) = 1 + t_v * (S - (l + r) / 2) := by ring
      rw [harg_eq] at hexp
      have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hhpos)
      have hLZ : 0 ≤ Lfn B_v b_v S * Z ^ 2 := mul_nonneg hLnonneg (sq_nonneg Z)
      linarith only [hF_le_pas, hpas_eq, hmul, hLZ]

private theorem checkStripChunk2_sound (P : Schur2Params)
    (hM : 0 < P.M) (hBN : 0 < P.BN) (hthD : 0 < P.thD) (htD : 0 < P.tD)
    (hhD : 0 < P.hD) (hhN : 0 < P.hN) :
    ∀ (strips : List Strip2) (cN cD eN eD : ℤ),
      strips ≠ [] → 0 < cD → 0 < eD → checkStripChunk2 P cN cD eN eD strips = true →
      ∀ S Z : ℝ, (cN : ℝ) / cD ≤ S → S ≤ (eN : ℝ) / eD →
        Ffn ((P.CcertN : ℝ) / P.M) ((P.AN : ℝ) / P.M) ((P.BN : ℝ) / P.M) ((P.bN : ℝ) / P.M) S -
          Lfn ((P.BN : ℝ) / P.M) ((P.bN : ℝ) / P.M) S * Z ^ 2 ≤
          Real.exp (((1 + (P.thN : ℝ) / P.thD) / 2) * S + (1 - (P.thN : ℝ) / P.thD) * Z) ∧
        Ffn ((P.CcertN : ℝ) / P.M) ((P.AN : ℝ) / P.M) ((P.BN : ℝ) / P.M) ((P.bN : ℝ) / P.M) S -
          Lfn ((P.BN : ℝ) / P.M) ((P.bN : ℝ) / P.M) S * Z ^ 2 ≤
          ((P.hN : ℝ) / P.hD) * Real.exp (((P.tN : ℝ) / P.tD) * S)
  | [], _, _, _, _, hne, _, _, _, _, _, _, _ => (hne rfl).elim
  | st :: rest, cN, cD, eN, eD, _, hcD, heD, hchk, S, Z, hlo, hhi => by
      simp only [checkStripChunk2, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlink, hst⟩, hrest⟩
      have hdLR : 0 < st.dLR := by
        unfold checkStrip2 at hst
        by_contra hle; push Not at hle
        have : (!(0 < st.dLR && st.lN < st.rN)) = true := by simp [not_lt.mpr hle]
        simp [this] at hst
      have hl_eq : (st.lN : ℝ) / st.dLR = (cN : ℝ) / cD := by
        have hcR : (0 : ℝ) < cD := by exact_mod_cast hcD
        have hdR : (0 : ℝ) < st.dLR := by exact_mod_cast hdLR
        rw [div_eq_div_iff (ne_of_gt hdR) (ne_of_gt hcR)]
        exact_mod_cast hlink
      by_cases hle : S ≤ (st.rN : ℝ) / st.dLR
      · exact checkStrip2_sound P st hM hBN hthD htD hhD hhN hst S Z (hl_eq ▸ hlo) hle
      · push Not at hle
        cases rest with
        | nil =>
          simp only [checkStripChunk2, decide_eq_true_eq] at hrest
          have hr_eq : (st.rN : ℝ) / st.dLR = (eN : ℝ) / eD := by
            have hdR : (0 : ℝ) < st.dLR := by exact_mod_cast hdLR
            have heR : (0 : ℝ) < eD := by exact_mod_cast heD
            rw [div_eq_div_iff (ne_of_gt hdR) (ne_of_gt heR)]
            exact_mod_cast hrest
          linarith
        | cons st2 rest2 =>
          exact checkStripChunk2_sound P hM hBN hthD htD hhD hhN (st2 :: rest2)
            st.rN st.dLR eN eD (List.cons_ne_nil _ _) hdLR heD hrest S Z (le_of_lt hle) hhi

private lemma exp_div_pow18_mono {α x0 x : ℝ} (hx0 : 0 < x0) (hα : 18 < α * x0) (hx : x0 ≤ x) :
    Real.exp (α * x0) / x0 ^ 18 ≤ Real.exp (α * x) / x ^ 18 := by
  have hxpos : 0 < x := lt_of_lt_of_le hx0 hx
  have hd : ∀ y ∈ Set.Ici x0, HasDerivAt (fun t => α * t - 18 * Real.log t) (α - 18 / y) y := by
    intro y hy
    have hypos : 0 < y := lt_of_lt_of_le hx0 hy
    have h := ((hasDerivAt_id y).const_mul α).sub ((Real.hasDerivAt_log (ne_of_gt hypos)).const_mul 18)
    convert h using 1
    · funext t; simp
    · field_simp [ne_of_gt hypos]
  have hmono : MonotoneOn (fun t => α * t - 18 * Real.log t) (Set.Ici x0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy' : x0 ≤ y := interior_subset hy
        have hypos : 0 < y := lt_of_lt_of_le hx0 hy'
        rw [(hd y hy').deriv]
        have : 18 / y ≤ 18 / x0 := div_le_div_of_nonneg_left (by norm_num) hx0 hy'
        have : 18 / x0 < α := (div_lt_iff₀ hx0).mpr hα
        linarith)
  have hle := hmono (le_rfl : x0 ∈ Set.Ici x0) hx hx
  have hexp := Real.exp_le_exp.mpr hle
  have hrew : ∀ y : ℝ, 0 < y → Real.exp (α * y - 18 * Real.log y) = Real.exp (α * y) / y ^ 18 := by
    intro y hy
    rw [Real.exp_sub, show (18 : ℝ) * Real.log y = ((18 : ℕ) : ℝ) * Real.log y by norm_num, Real.exp_nat_mul, Real.exp_log hy]
  rw [hrew x0 hx0, hrew x hxpos] at hexp
  exact hexp

private lemma schur2_left_tail (P : Schur2Params)
    (hM : 0 < P.M) (ha0D : 0 < P.a0D) (hb0D : 0 < P.beta0D)
    (hV0pos : 0 < -P.Slo) (hbV0 : P.bN * (-P.Slo) ≤ 16 * P.M)
    (hCAlo : P.CcertN + P.AN * P.Slo < 0) (ha0V0 : 18 * P.a0D < P.a0N * (-P.Slo))
    (hLeftTail : P.BN * (-P.Slo) * (-P.Slo) * P.beta0D * DBOX <
      4 * P.M * P.beta0N * expLB (P.a0N * (-P.Slo)) P.a0D 12 DBOX)
    (hhpos : 0 < (P.hN : ℝ) / P.hD) (hbeta_pos : 0 < (P.beta0N : ℝ) / P.beta0D)
    (hApos : 0 < (P.AN : ℝ) / P.M) (hBpos : 0 < (P.BN : ℝ) / P.M) (hbpos : 0 < (P.bN : ℝ) / P.M)
    (S Z' : ℝ) (hleft : S ≤ (P.Slo : ℝ)) :
    let th : ℝ := (P.thN : ℝ) / P.thD
    let t_v : ℝ := (P.tN : ℝ) / P.tD
    let h_v : ℝ := (P.hN : ℝ) / P.hD
    let a0 : ℝ := (P.a0N : ℝ) / P.a0D
    let beta0 : ℝ := (P.beta0N : ℝ) / P.beta0D
    let A_v : ℝ := (P.AN : ℝ) / P.M
    let B_v : ℝ := (P.BN : ℝ) / P.M
    let b_v : ℝ := (P.bN : ℝ) / P.M
    let Ccert : ℝ := (P.CcertN : ℝ) / P.M
    Ffn Ccert A_v B_v b_v S - Lfn B_v b_v S * Z' ^ 2 ≤
      Real.exp (((1 + th) / 2) * S + (1 - th) * Z') + beta0 * Real.exp (-a0 * S) ∧
    Ffn Ccert A_v B_v b_v S - Lfn B_v b_v S * Z' ^ 2 ≤
      h_v * Real.exp (t_v * S) + beta0 * Real.exp (-a0 * S) := by
  intro th t_v h_v a0 beta0 A_v B_v b_v Ccert
  have hDBOX : (0 : ℤ) < DBOX := by unfold DBOX; positivity
  have hDBOXR : (0 : ℝ) < DBOX := by exact_mod_cast hDBOX
  have hMR : (0 : ℝ) < P.M := by exact_mod_cast hM
  have ha0DR : (0 : ℝ) < P.a0D := by exact_mod_cast ha0D
  have hb0DR : (0 : ℝ) < P.beta0D := by exact_mod_cast hb0D
  have hLnn : 0 ≤ Lfn B_v b_v S := mul_nonneg (le_of_lt hBpos) (Even.pow_nonneg ⟨8, rfl⟩ _)
  set v : ℝ := -S
  set V0 : ℝ := ((-P.Slo : ℤ) : ℝ)
  have hV0posR : 0 < V0 := by dsimp [V0]; exact_mod_cast hV0pos
  have hv_ge : V0 ≤ v := by dsimp [V0, v]; push_cast; linarith only [hleft]
  have hvpos : 0 < v := lt_of_lt_of_le hV0posR hv_ge
  have hCA_neg : Ccert + A_v * S ≤ 0 := by
    have h1 : Ccert + A_v * (P.Slo : ℝ) < 0 := by
      dsimp [Ccert, A_v]
      have : (P.CcertN : ℝ) + (P.AN : ℝ) * (P.Slo : ℝ) < 0 := by exact_mod_cast hCAlo
      rw [div_mul_eq_mul_div, ← add_div]; exact div_neg_of_neg_of_pos this hMR
    nlinarith only [h1, hleft, hApos]
  have habs : |1 + b_v * S / 16| ≤ v / V0 := by
    have hbV : b_v * V0 ≤ 16 := by
      dsimp [b_v, V0]; rw [div_mul_eq_mul_div, div_le_iff₀ hMR]; exact_mod_cast hbV0
    have h1 : 1 ≤ v / V0 := (one_le_div hV0posR).mpr hv_ge
    have h2 : b_v * v / 16 ≤ v / V0 := by
      have : b_v / 16 ≤ 1 / V0 := by rw [div_le_div_iff₀ (by norm_num) hV0posR]; linarith only [hbV]
      calc b_v * v / 16 = (b_v / 16) * v := by ring
        _ ≤ (1 / V0) * v := mul_le_mul_of_nonneg_right this (le_of_lt hvpos)
        _ = v / V0 := by ring
    rw [abs_le]
    have hS_neg : b_v * S / 16 = -(b_v * v / 16) := by dsimp [v]; ring
    rw [hS_neg]
    have hbvnn : 0 ≤ b_v * v / 16 := by positivity
    constructor <;> linarith only [h1, h2, hbvnn]
  have hF_ub : Ffn Ccert A_v B_v b_v S ≤ (B_v * V0 ^ 2 / 4) * (v / V0) ^ 18 := by
    have hpow16 : (1 + b_v * S / 16) ^ 16 ≤ (v / V0) ^ 16 := by
      rw [show (16 : ℕ) = 2 * 8 by rfl, pow_mul, pow_mul, ← sq_abs (1 + b_v * S / 16)]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) habs 2) 8
    have hL_ub : Lfn B_v b_v S ≤ B_v * (v / V0) ^ 16 :=
      mul_le_mul_of_nonneg_left hpow16 (le_of_lt hBpos)
    have hS2 : S ^ 2 = v ^ 2 := by dsimp [v]; ring
    dsimp [Ffn]
    calc Ccert + A_v * S + Lfn B_v b_v S * S ^ 2 / 4
        ≤ 0 + (B_v * (v / V0) ^ 16) * v ^ 2 / 4 := by
          rw [hS2]; nlinarith only [hCA_neg, hL_ub, sq_nonneg v]
      _ = (B_v * V0 ^ 2 / 4) * (v / V0) ^ 18 := by field_simp [ne_of_gt hV0posR]; ring
  have hleft_V0 : B_v * V0 ^ 2 / 4 < beta0 * Real.exp (a0 * V0) := by
    have heL := expLB_div_le_exp (P.a0N * (-P.Slo)) P.a0D 12 DBOX ha0D hDBOX
    have harg : ((P.a0N * (-P.Slo) : ℤ) : ℝ) / (P.a0D : ℝ) = a0 * V0 := by
      dsimp [a0, V0]; push_cast; ring
    rw [harg] at heL
    have hI : (P.BN : ℝ) * V0 * V0 * P.beta0D * DBOX <
        4 * P.M * P.beta0N * (expLB (P.a0N * (-P.Slo)) P.a0D 12 DBOX : ℝ) := by
      dsimp [V0]; exact_mod_cast hLeftTail
    have h1 : B_v * V0 ^ 2 / 4 < beta0 * ((expLB (P.a0N * (-P.Slo)) P.a0D 12 DBOX : ℝ) / DBOX) := by
      have hL : B_v * V0 ^ 2 / 4 = ((P.BN : ℝ) * V0 * V0) / (4 * P.M) := by dsimp [B_v]; ring
      have hR : beta0 * ((expLB (P.a0N * (-P.Slo)) P.a0D 12 DBOX : ℝ) / DBOX) =
          ((P.beta0N : ℝ) * (expLB (P.a0N * (-P.Slo)) P.a0D 12 DBOX : ℝ)) / (P.beta0D * DBOX) := by
        dsimp [beta0]; ring
      rw [hL, hR, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only [hI]
    nlinarith only [h1, heL, hbeta_pos]
  have ha0V0R : 18 < a0 * V0 := by
    dsimp [a0, V0]; rw [div_mul_eq_mul_div, lt_div_iff₀ ha0DR]; exact_mod_cast ha0V0
  have hmono := exp_div_pow18_mono hV0posR ha0V0R hv_ge
  have hF_le_buf : Ffn Ccert A_v B_v b_v S ≤ beta0 * Real.exp (-a0 * S) := by
    have hnegS : -a0 * S = a0 * v := by dsimp [v]; ring
    rw [hnegS]
    have hv18 : 0 < v ^ 18 := pow_pos hvpos 18
    have hV018 : 0 < V0 ^ 18 := pow_pos hV0posR 18
    have hstep1 : (B_v * V0 ^ 2 / 4) / V0 ^ 18 ≤ beta0 * (Real.exp (a0 * V0) / V0 ^ 18) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_of_lt hleft_V0) (le_of_lt hV018)
    have hstep2 : beta0 * (Real.exp (a0 * V0) / V0 ^ 18) ≤ beta0 * (Real.exp (a0 * v) / v ^ 18) :=
      mul_le_mul_of_nonneg_left hmono (le_of_lt hbeta_pos)
    have hstep3 := mul_le_mul_of_nonneg_right (le_trans hstep1 hstep2) (le_of_lt hv18)
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hv18)] at hstep3
    have hrew : (B_v * V0 ^ 2 / 4) / V0 ^ 18 * v ^ 18 = (B_v * V0 ^ 2 / 4) * (v / V0) ^ 18 := by
      rw [div_pow]; ring
    linarith only [hF_ub, hstep3, hrew]
  have hLZ : 0 ≤ Lfn B_v b_v S * Z' ^ 2 := mul_nonneg hLnn (sq_nonneg Z')
  constructor
  · linarith only [hF_le_buf, hLZ, Real.exp_pos (((1 + th) / 2) * S + (1 - th) * Z')]
  · linarith only [hF_le_buf, hLZ, mul_pos hhpos (Real.exp_pos (t_v * S))]

private lemma schur2_right_tail (P : Schur2Params)
    (hM : 0 < P.M) (hthD : 0 < P.thD) (htD : 0 < P.tD) (hhD : 0 < P.hD)
    (hShi1 : 1 ≤ P.Shi)
    (hRightZ : 400 * (P.CcertN + P.AN * P.Shi + P.M) * ((16 * P.M : ℤ) ^ 16) <
      21 * P.BN * ((16 * P.M + P.bN * P.Shi : ℤ) ^ 16) * P.Shi)
    (halpPos : 0 < 21 * P.thN - P.thD) (halpShi : 18 * (20 * P.thD) < (21 * P.thN - P.thD) * P.Shi)
    (halpLeT : (21 * P.thN - P.thD) * P.tD ≤ 20 * P.thD * P.tN)
    (hRightTail : (4 * (P.CcertN + P.AN * P.Shi) * ((16 * P.M : ℤ) ^ 16) +
        P.BN * ((16 * P.M + P.bN * P.Shi : ℤ) ^ 16) * P.Shi * P.Shi) * P.hD * DBOX <
      4 * P.M * ((16 * P.M : ℤ) ^ 16) * P.hN *
        expLB ((21 * P.thN - P.thD) * P.Shi) (20 * P.thD) 12 DBOX)
    (hth1 : (P.thN : ℝ) / P.thD < 1) (hhpos : 0 < (P.hN : ℝ) / P.hD) (hhle1 : (P.hN : ℝ) / P.hD ≤ 1)
    (hbeta_pos : 0 < (P.beta0N : ℝ) / P.beta0D)
    (hApos : 0 < (P.AN : ℝ) / P.M) (hBpos : 0 < (P.BN : ℝ) / P.M) (hbpos : 0 < (P.bN : ℝ) / P.M)
    (hCpos : 0 < (P.CcertN : ℝ) / P.M)
    (S Z' : ℝ) (hright : (P.Shi : ℝ) ≤ S) :
    let th : ℝ := (P.thN : ℝ) / P.thD
    let t_v : ℝ := (P.tN : ℝ) / P.tD
    let h_v : ℝ := (P.hN : ℝ) / P.hD
    let a0 : ℝ := (P.a0N : ℝ) / P.a0D
    let beta0 : ℝ := (P.beta0N : ℝ) / P.beta0D
    let A_v : ℝ := (P.AN : ℝ) / P.M
    let B_v : ℝ := (P.BN : ℝ) / P.M
    let b_v : ℝ := (P.bN : ℝ) / P.M
    let Ccert : ℝ := (P.CcertN : ℝ) / P.M
    Ffn Ccert A_v B_v b_v S - Lfn B_v b_v S * Z' ^ 2 ≤
      Real.exp (((1 + th) / 2) * S + (1 - th) * Z') + beta0 * Real.exp (-a0 * S) ∧
    Ffn Ccert A_v B_v b_v S - Lfn B_v b_v S * Z' ^ 2 ≤
      h_v * Real.exp (t_v * S) + beta0 * Real.exp (-a0 * S) := by
  intro th t_v h_v a0 beta0 A_v B_v b_v Ccert
  have hDBOX : (0 : ℤ) < DBOX := by unfold DBOX; positivity
  have hDBOXR : (0 : ℝ) < DBOX := by exact_mod_cast hDBOX
  have hMR : (0 : ℝ) < P.M := by exact_mod_cast hM
  have hthDR : (0 : ℝ) < P.thD := by exact_mod_cast hthD
  have htDR : (0 : ℝ) < P.tD := by exact_mod_cast htD
  have hhDR : (0 : ℝ) < P.hD := by exact_mod_cast hhD
  have hLnn : 0 ≤ Lfn B_v b_v S := mul_nonneg (le_of_lt hBpos) (Even.pow_nonneg ⟨8, rfl⟩ _)
  have hbuf_pos : 0 < beta0 * Real.exp (-a0 * S) := mul_pos hbeta_pos (Real.exp_pos _)
  set S0 : ℝ := (P.Shi : ℝ)
  have hS01 : 1 ≤ S0 := by dsimp [S0]; exact_mod_cast hShi1
  have hS0pos : 0 < S0 := by linarith only [hS01]
  have hSpos : 0 < S := lt_of_lt_of_le hS0pos hright
  have hL_ge : Lfn B_v b_v S0 ≤ Lfn B_v b_v S := by
    dsimp [Lfn]
    have h1 : 0 ≤ 1 + b_v * S0 / 16 := by positivity
    have h2 : 1 + b_v * S0 / 16 ≤ 1 + b_v * S / 16 := by nlinarith only [hbpos, hright]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 16) (le_of_lt hBpos)
  by_cases hbigZ : (11 / 20 : ℝ) * S ≤ |Z'|
  · have hZ2 : (121 / 400 : ℝ) * S ^ 2 ≤ Z' ^ 2 := by
      rw [← sq_abs Z']
      have h := pow_le_pow_left₀ (by positivity) hbigZ 2
      linarith only [h]
    have hLZ_big : Ccert + A_v * S < Lfn B_v b_v S * (Z' ^ 2 - S ^ 2 / 4) := by
      have hL0_big : Ccert + A_v * S0 + 1 < Lfn B_v b_v S0 * (21 / 400 : ℝ) * S0 := by
        dsimp [Ccert, A_v, Lfn, B_v, b_v, S0]
        have h1b : 1 + (P.bN : ℝ) / P.M * (P.Shi : ℝ) / 16 =
            ((16 * P.M + P.bN * P.Shi : ℤ) : ℝ) / ((16 * P.M : ℤ) : ℝ) := by
          push_cast; field_simp [ne_of_gt hMR]
        rw [h1b, div_pow]
        have hpD16 : (0 : ℝ) < ((16 * P.M : ℤ) : ℝ) ^ 16 := by positivity
        have hI : 400 * ((P.CcertN : ℝ) + (P.AN : ℝ) * P.Shi + P.M) * ((16 * P.M : ℤ) : ℝ) ^ 16 <
            21 * P.BN * ((16 * P.M + P.bN * P.Shi : ℤ) : ℝ) ^ 16 * P.Shi := by exact_mod_cast hRightZ
        have hrew1 : (P.CcertN : ℝ) / P.M + (P.AN : ℝ) / P.M * P.Shi + 1 =
            ((P.CcertN : ℝ) + P.AN * P.Shi + P.M) / P.M := by field_simp [ne_of_gt hMR]
        rw [hrew1]
        have hrew2 : (P.BN : ℝ) / P.M * (((16 * P.M + P.bN * P.Shi : ℤ) : ℝ) ^ 16 / ((16 * P.M : ℤ) : ℝ) ^ 16) *
            (21 / 400) * P.Shi =
            (21 * P.BN * ((16 * P.M + P.bN * P.Shi : ℤ) : ℝ) ^ 16 * P.Shi) / (400 * P.M * ((16 * P.M : ℤ) : ℝ) ^ 16) := by ring
        rw [hrew2, div_lt_div_iff₀ hMR (by positivity)]
        have hI' := mul_lt_mul_of_pos_right hI hMR
        linarith only [hI']
      have hlin_ub : Ccert + A_v * S ≤ (Ccert + A_v * S0) * (S / S0) := by
        have hratio : 1 ≤ S / S0 := (one_le_div hS0pos).mpr hright
        have hrew : (Ccert + A_v * S0) * (S / S0) = Ccert * (S / S0) + A_v * S := by
          field_simp [ne_of_gt hS0pos]
        nlinarith only [hCpos, hratio, hrew]
      have hS_ge_ratio : S / S0 ≤ S := by
        rw [div_le_iff₀ hS0pos]; nlinarith only [hS01, hSpos]
      have hL_term : (Lfn B_v b_v S0 * (21 / 400 : ℝ) * S0) * S ≤ Lfn B_v b_v S * (21 / 400 : ℝ) * S ^ 2 := by
        have hL0nn : 0 ≤ Lfn B_v b_v S0 := by
          dsimp [Lfn]; exact mul_nonneg (le_of_lt hBpos) (Even.pow_nonneg ⟨8, rfl⟩ _)
        have h1 : Lfn B_v b_v S0 * S0 ≤ Lfn B_v b_v S * S :=
          mul_le_mul hL_ge hright (le_of_lt hS0pos) (le_trans hL0nn hL_ge)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (21 / 400 : ℝ) * S)
        have hL1 : (Lfn B_v b_v S0 * (21 / 400 : ℝ) * S0) * S = (Lfn B_v b_v S0 * S0) * ((21 / 400 : ℝ) * S) := by ring
        have hR1 : Lfn B_v b_v S * (21 / 400 : ℝ) * S ^ 2 = (Lfn B_v b_v S * S) * ((21 / 400 : ℝ) * S) := by ring
        linarith only [h2, hL1, hR1]
      have hZgap : (21 / 400 : ℝ) * S ^ 2 ≤ Z' ^ 2 - S ^ 2 / 4 := by linarith only [hZ2]
      have hstep := mul_le_mul_of_nonneg_left hZgap hLnn
      have hCApos : 0 < Ccert + A_v * S0 := by nlinarith only [hCpos, hApos, hS0pos]
      nlinarith only [hlin_ub, hS_ge_ratio, hCApos, hL0_big, hSpos, hL_term, hstep]
    have hneg : Ffn Ccert A_v B_v b_v S - Lfn B_v b_v S * Z' ^ 2 < 0 := by
      dsimp [Ffn]; linarith only [hLZ_big]
    constructor
    · linarith only [hneg, hbuf_pos, Real.exp_pos (((1 + th) / 2) * S + (1 - th) * Z')]
    · linarith only [hneg, hbuf_pos, mul_pos hhpos (Real.exp_pos (t_v * S))]
  · push Not at hbigZ
    set alp : ℝ := (21 * th - 1) / 20
    have halp_eq : ((21 * P.thN - P.thD : ℤ) : ℝ) / ((20 * P.thD : ℤ) : ℝ) = alp := by
      dsimp [alp, th]; push_cast; field_simp [ne_of_gt hthDR]
    have halp_pos : 0 < alp := by
      rw [← halp_eq]; exact div_pos (by exact_mod_cast halpPos) (by positivity)
    have halp_le_t : alp ≤ t_v := by
      rw [← halp_eq]; dsimp [t_v]
      rw [div_le_div_iff₀ (by positivity) htDR]
      have hI : ((21 * P.thN - P.thD : ℤ) : ℝ) * P.tD ≤ ((20 * P.thD : ℤ) : ℝ) * P.tN := by exact_mod_cast halpLeT
      linarith only [hI]
    have halpS0 : 18 < alp * S0 := by
      rw [← halp_eq]; dsimp [S0]
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      exact_mod_cast halpShi
    have hact_ge : alp * S ≤ ((1 + th) / 2) * S + (1 - th) * Z' := by
      have hZl : -(11 / 20 : ℝ) * S ≤ Z' := by linarith only [(abs_lt.mp hbigZ).1]
      have h1th : 0 < 1 - th := sub_pos.mpr hth1
      have hrew : alp * S = ((1 + th) / 2) * S + (1 - th) * (-(11 / 20 : ℝ) * S) := by dsimp [alp]; ring
      nlinarith only [hZl, h1th, hrew]
    have hresp1 : h_v * Real.exp (alp * S) ≤ Real.exp (((1 + th) / 2) * S + (1 - th) * Z') := by
      calc h_v * Real.exp (alp * S) ≤ 1 * Real.exp (alp * S) :=
            mul_le_mul_of_nonneg_right hhle1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (alp * S) := one_mul _
        _ ≤ Real.exp (((1 + th) / 2) * S + (1 - th) * Z') := Real.exp_le_exp.mpr hact_ge
    have hresp2 : h_v * Real.exp (alp * S) ≤ h_v * Real.exp (t_v * S) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right halp_le_t (le_of_lt hSpos)))
        (le_of_lt hhpos)
    have hFS_anti : Ffn Ccert A_v B_v b_v S / S ^ 18 ≤ Ffn Ccert A_v B_v b_v S0 / S0 ^ 18 := by
      have hrew : ∀ x : ℝ, 0 < x → Ffn Ccert A_v B_v b_v x / x ^ 18 =
          Ccert / x ^ 18 + A_v / x ^ 17 + (B_v / 4) * (1 / x + b_v / 16) ^ 16 := by
        intro x hx
        dsimp [Ffn, Lfn]
        have hpow : (1 + b_v * x / 16) ^ 16 * x ^ 2 / x ^ 18 = (1 / x + b_v / 16) ^ 16 := by
          have : (1 + b_v * x / 16) / x = 1 / x + b_v / 16 := by field_simp [ne_of_gt hx]
          rw [← this, div_pow]
          field_simp [ne_of_gt hx]
        have : (Ccert + A_v * x + B_v * (1 + b_v * x / 16) ^ 16 * x ^ 2 / 4) / x ^ 18 =
            Ccert / x ^ 18 + A_v / x ^ 17 + (B_v / 4) * ((1 + b_v * x / 16) ^ 16 * x ^ 2 / x ^ 18) := by
          field_simp [ne_of_gt hx]
        rw [this, hpow]
      rw [hrew S hSpos, hrew S0 hS0pos]
      have ht1 : Ccert / S ^ 18 ≤ Ccert / S0 ^ 18 :=
        div_le_div_of_nonneg_left (le_of_lt hCpos) (pow_pos hS0pos 18) (pow_le_pow_left₀ (le_of_lt hS0pos) hright 18)
      have ht2 : A_v / S ^ 17 ≤ A_v / S0 ^ 17 :=
        div_le_div_of_nonneg_left (le_of_lt hApos) (pow_pos hS0pos 17)
          (pow_le_pow_left₀ (le_of_lt hS0pos) hright 17)
      have hinv : 1 / S + b_v / 16 ≤ 1 / S0 + b_v / 16 := by
        have h := div_le_div_of_nonneg_left zero_le_one hS0pos hright; linarith only [h]
      have ht3 : (B_v / 4) * (1 / S + b_v / 16) ^ 16 ≤ (B_v / 4) * (1 / S0 + b_v / 16) ^ 16 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 16) (by positivity)
      linarith only [ht1, ht2, ht3]
    have hFS0_lt : Ffn Ccert A_v B_v b_v S0 < h_v * Real.exp (alp * S0) := by
      have heR := expLB_div_le_exp ((21 * P.thN - P.thD) * P.Shi) (20 * P.thD) 12 DBOX (by positivity) hDBOX
      have hargR : (((21 * P.thN - P.thD) * P.Shi : ℤ) : ℝ) / ((20 * P.thD : ℤ) : ℝ) = alp * S0 := by
        rw [← halp_eq]; dsimp [S0]; push_cast; ring
      rw [hargR] at heR
      have h1b : 1 + b_v * S0 / 16 = ((16 * P.M + P.bN * P.Shi : ℤ) : ℝ) / ((16 * P.M : ℤ) : ℝ) := by
        dsimp [b_v, S0]; push_cast; field_simp [ne_of_gt hMR]
      have hFS0_eq : Ffn Ccert A_v B_v b_v S0 =
          ((4 * (P.CcertN + P.AN * P.Shi) * ((16 * P.M : ℤ) ^ 16) +
            P.BN * ((16 * P.M + P.bN * P.Shi : ℤ) ^ 16) * P.Shi * P.Shi : ℤ) : ℝ) /
          (4 * (P.M : ℝ) * ((16 * P.M : ℤ) : ℝ) ^ 16) := by
        dsimp [Ffn, Lfn, Ccert, A_v, B_v, S0]
        rw [h1b, div_pow]; push_cast
        have hpne : ((16 * P.M : ℤ) : ℝ) ≠ 0 := by positivity
        field_simp [ne_of_gt hMR, hpne]
      have hI : ((4 * (P.CcertN + P.AN * P.Shi) * ((16 * P.M : ℤ) ^ 16) +
            P.BN * ((16 * P.M + P.bN * P.Shi : ℤ) ^ 16) * P.Shi * P.Shi : ℤ) : ℝ) * P.hD * DBOX <
          4 * P.M * ((16 * P.M : ℤ) : ℝ) ^ 16 * P.hN *
            (expLB ((21 * P.thN - P.thD) * P.Shi) (20 * P.thD) 12 DBOX : ℝ) := by
        exact_mod_cast hRightTail
      have hstep : Ffn Ccert A_v B_v b_v S0 <
          h_v * ((expLB ((21 * P.thN - P.thD) * P.Shi) (20 * P.thD) 12 DBOX : ℝ) / DBOX) := by
        rw [hFS0_eq]
        have hR : h_v * ((expLB ((21 * P.thN - P.thD) * P.Shi) (20 * P.thD) 12 DBOX : ℝ) / DBOX) =
            ((P.hN : ℝ) * (expLB ((21 * P.thN - P.thD) * P.Shi) (20 * P.thD) 12 DBOX : ℝ)) / (P.hD * DBOX) := by
          dsimp [h_v]; ring
        rw [hR, div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith only [hI]
      nlinarith only [hstep, heR, hhpos]
    have hmono := exp_div_pow18_mono hS0pos halpS0 hright
    have hF_le : Ffn Ccert A_v B_v b_v S ≤ h_v * Real.exp (alp * S) := by
      have hS18 : 0 < S ^ 18 := pow_pos hSpos 18
      have hS018 : 0 < S0 ^ 18 := pow_pos hS0pos 18
      have h1 : Ffn Ccert A_v B_v b_v S0 / S0 ^ 18 ≤ h_v * (Real.exp (alp * S0) / S0 ^ 18) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_of_lt hFS0_lt) (le_of_lt hS018)
      have h2 : h_v * (Real.exp (alp * S0) / S0 ^ 18) ≤ h_v * (Real.exp (alp * S) / S ^ 18) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt hhpos)
      have h3 := mul_le_mul_of_nonneg_right (le_trans (le_trans hFS_anti h1) h2) (le_of_lt hS18)
      rw [div_mul_cancel₀ _ (ne_of_gt hS18), mul_assoc, div_mul_cancel₀ _ (ne_of_gt hS18)] at h3
      exact h3
    have hLZ : 0 ≤ Lfn B_v b_v S * Z' ^ 2 := mul_nonneg hLnn (sq_nonneg Z')
    exact ⟨by linarith only [hF_le, hresp1, hLZ, hbuf_pos], by linarith only [hF_le, hresp2, hLZ, hbuf_pos]⟩

public theorem schur2_cert_sound (P : Schur2Params) (strips : List Strip2)
    (hne : strips ≠ [])
    (hhdr : checkHeader2 P = true)
    (hcov : checkStripChunk2 P P.Slo 1 P.Shi 1 strips = true) :
    let th : ℝ := (P.thN : ℝ) / P.thD
    let t_v : ℝ := (P.tN : ℝ) / P.tD
    let h_v : ℝ := (P.hN : ℝ) / P.hD
    let pStar : ℝ := (P.pStarN : ℝ) / P.pStarD
    let JStar : ℝ := (P.JStarN : ℝ) / P.JStarD
    let a0 : ℝ := (P.a0N : ℝ) / P.a0D
    let beta0 : ℝ := (P.beta0N : ℝ) / P.beta0D
    let A_v : ℝ := (P.AN : ℝ) / P.M
    let B_v : ℝ := (P.BN : ℝ) / P.M
    let b_v : ℝ := (P.bN : ℝ) / P.M
    let Cnet : ℝ := (P.CnetN : ℝ) / P.M
    let Ccert : ℝ := (P.CcertN : ℝ) / P.M
    (0 < th ∧ th < 1 ∧ 0 < t_v ∧ t_v < 1 ∧ 0 < h_v ∧ h_v ≤ 1 ∧
     0 < pStar ∧ pStar < 1 ∧ 0 < JStar ∧ 0 < a0 ∧ 0 < beta0 ∧
     0 < A_v ∧ 0 < B_v ∧ 0 < b_v ∧ 0 < Cnet ∧ Cnet < Ccert) ∧
    (∀ p1 p2 J1 J2 : ℝ, pStar < p1 → p1 < 1 → pStar < p2 → p2 < 1 →
      0 < J1 → J1 ≤ JStar → 0 < J2 → J2 ≤ JStar →
      -p1 ≤ (1 - p1) * (-a0) ∧ -p2 ≤ (1 - p2) * (-a0) ∧
      beta0 * Real.exp (J1 * divK p1 (-a0) + J2 * divK p2 (-a0)) < Ccert - Cnet) ∧
    (∀ x y : ℝ,
      Ccert + schur2Poly A_v B_v b_v x y ≤
        Real.exp (x + th * y) + beta0 * Real.exp (-a0 * (x + y)) ∧
      Ccert + schur2Poly A_v B_v b_v x y ≤
        Real.exp (y + th * x) + beta0 * Real.exp (-a0 * (x + y)) ∧
      Ccert + schur2Poly A_v B_v b_v x y ≤
        h_v * Real.exp (t_v * (x + y)) + beta0 * Real.exp (-a0 * (x + y))) := by
  intro th t_v h_v pStar JStar a0 beta0 A_v B_v b_v Cnet Ccert
  unfold checkHeader2 at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hhdr
  rcases hhdr with
    ⟨hthD, hthN, hthlt, htD, htN, htlt, hhD, hhN, hhle,
      hpD, hpN, hplt, hJD, hJN, ha0D, ha0N, hb0D, hb0N, hM, hAN, hBN, hbN, hCnet, hCnetlt,
      hadm, hfee, hV0pos, hbV0, hCAlo, ha0V0, heLeftPos, hLeftTail, hShi1, hRightZ,
      halpPos, halpShi, halpLeT, heRightPos, hRightTail⟩
  have hDBOX : (0 : ℤ) < DBOX := by unfold DBOX; positivity
  have hDBOXR : (0 : ℝ) < DBOX := by exact_mod_cast hDBOX
  have hMR : (0 : ℝ) < P.M := by exact_mod_cast hM
  have hthDR : (0 : ℝ) < P.thD := by exact_mod_cast hthD
  have htDR : (0 : ℝ) < P.tD := by exact_mod_cast htD
  have hhDR : (0 : ℝ) < P.hD := by exact_mod_cast hhD
  have hpDR : (0 : ℝ) < P.pStarD := by exact_mod_cast hpD
  have hJDR : (0 : ℝ) < P.JStarD := by exact_mod_cast hJD
  have ha0DR : (0 : ℝ) < P.a0D := by exact_mod_cast ha0D
  have hb0DR : (0 : ℝ) < P.beta0D := by exact_mod_cast hb0D
  have hparams : 0 < th ∧ th < 1 ∧ 0 < t_v ∧ t_v < 1 ∧ 0 < h_v ∧ h_v ≤ 1 ∧
      0 < pStar ∧ pStar < 1 ∧ 0 < JStar ∧ 0 < a0 ∧ 0 < beta0 ∧
      0 < A_v ∧ 0 < B_v ∧ 0 < b_v ∧ 0 < Cnet ∧ Cnet < Ccert := by
    refine ⟨div_pos (by exact_mod_cast hthN) hthDR, (div_lt_one hthDR).mpr (by exact_mod_cast hthlt),
      div_pos (by exact_mod_cast htN) htDR, (div_lt_one htDR).mpr (by exact_mod_cast htlt),
      div_pos (by exact_mod_cast hhN) hhDR, (div_le_one hhDR).mpr (by exact_mod_cast hhle),
      div_pos (by exact_mod_cast hpN) hpDR, (div_lt_one hpDR).mpr (by exact_mod_cast hplt),
      div_pos (by exact_mod_cast hJN) hJDR, div_pos (by exact_mod_cast ha0N) ha0DR,
      div_pos (by exact_mod_cast hb0N) hb0DR, div_pos (by exact_mod_cast hAN) hMR,
      div_pos (by exact_mod_cast hBN) hMR, div_pos (by exact_mod_cast hbN) hMR,
      div_pos (by exact_mod_cast hCnet) hMR,
      div_lt_div_of_pos_right (by exact_mod_cast hCnetlt) hMR⟩
  refine ⟨hparams, ?_, ?_⟩
  ·
    intro p1 p2 J1 J2 hp1l hp1u hp2l hp2u hJ1l hJ1u hJ2l hJ2u
    have hadmR : a0 * (1 - pStar) ≤ pStar := by
      dsimp [a0, pStar]
      rw [one_sub_div (ne_of_gt hpDR), div_mul_div_comm, div_le_div_iff₀ (mul_pos ha0DR hpDR) hpDR]
      have hI : (P.a0N : ℝ) * ((P.pStarD : ℝ) - P.pStarN) ≤ (P.pStarN : ℝ) * P.a0D := by exact_mod_cast hadm
      have hmul := mul_le_mul_of_nonneg_right hI (le_of_lt hpDR)
      linarith only [hmul]
    have ha0_pos : 0 < a0 := hparams.2.2.2.2.2.2.2.2.2.1
    have hbeta0_pos : 0 < beta0 := hparams.2.2.2.2.2.2.2.2.2.2.1
    have hpS_pos : 0 < pStar := hparams.2.2.2.2.2.2.1
    have ha0_le1 : a0 * (1 - p1) ≤ p1 := by
      have : a0 * (1 - p1) < a0 * (1 - pStar) := mul_lt_mul_of_pos_left (by linarith only [hp1l]) ha0_pos
      linarith only [this, hadmR, hp1l]
    have ha0_le2 : a0 * (1 - p2) ≤ p2 := by
      have : a0 * (1 - p2) < a0 * (1 - pStar) := mul_lt_mul_of_pos_left (by linarith only [hp2l]) ha0_pos
      linarith only [this, hadmR, hp2l]
    refine ⟨by linarith only [ha0_le1], by linarith only [ha0_le2], ?_⟩
    have hd1 : divK p1 (-a0) ≤ Real.log (1 + a0) :=
      divK_neg_le_log (lt_trans hpS_pos hp1l) hp1u (le_of_lt ha0_pos) ha0_le1
    have hd2 : divK p2 (-a0) ≤ Real.log (1 + a0) :=
      divK_neg_le_log (lt_trans hpS_pos hp2l) hp2u (le_of_lt ha0_pos) ha0_le2
    set nExp : ℕ := ((2 * P.JStarN + P.JStarD - 1) / P.JStarD).toNat
    have h2J_le : 2 * JStar ≤ (nExp : ℝ) := by
      have hnonneg : 0 ≤ (2 * P.JStarN + P.JStarD - 1) / P.JStarD :=
        Int.ediv_nonneg (by omega) (le_of_lt hJD)
      have hcast : ((nExp : ℕ) : ℤ) = (2 * P.JStarN + P.JStarD - 1) / P.JStarD := Int.toNat_of_nonneg hnonneg
      have hmul_ge : 2 * P.JStarN ≤ ((nExp : ℕ) : ℤ) * P.JStarD := by
        rw [hcast]
        have hrem := Int.emod_lt_of_pos (2 * P.JStarN + P.JStarD - 1) hJD
        have hdiv := Int.mul_ediv_add_emod (2 * P.JStarN + P.JStarD - 1) P.JStarD
        linarith only [hrem, hdiv]
      dsimp [JStar]; rw [mul_div_assoc', div_le_iff₀ hJDR]; exact_mod_cast hmul_ge
    have hlog_pos : 0 ≤ Real.log (1 + a0) := Real.log_nonneg (by linarith only [ha0_pos])
    have hexp_le : Real.exp (J1 * divK p1 (-a0) + J2 * divK p2 (-a0)) ≤ (1 + a0) ^ nExp := by
      have harg : J1 * divK p1 (-a0) + J2 * divK p2 (-a0) ≤ (nExp : ℝ) * Real.log (1 + a0) := by
        have hm1 : J1 * divK p1 (-a0) ≤ J1 * Real.log (1 + a0) := mul_le_mul_of_nonneg_left hd1 (le_of_lt hJ1l)
        have hm2 : J2 * divK p2 (-a0) ≤ J2 * Real.log (1 + a0) := mul_le_mul_of_nonneg_left hd2 (le_of_lt hJ2l)
        have hm3 : (J1 + J2) * Real.log (1 + a0) ≤ (2 * JStar) * Real.log (1 + a0) :=
          mul_le_mul_of_nonneg_right (by linarith only [hJ1u, hJ2u]) hlog_pos
        have hm4 : (2 * JStar) * Real.log (1 + a0) ≤ (nExp : ℝ) * Real.log (1 + a0) :=
          mul_le_mul_of_nonneg_right h2J_le hlog_pos
        linarith only [hm1, hm2, hm3, hm4]
      calc Real.exp (J1 * divK p1 (-a0) + J2 * divK p2 (-a0))
          ≤ Real.exp ((nExp : ℝ) * Real.log (1 + a0)) := Real.exp_le_exp.mpr harg
        _ = (1 + a0) ^ nExp := by
            rw [Real.exp_nat_mul, Real.exp_log (by linarith only [ha0_pos])]
    have hfeeR : beta0 * (1 + a0) ^ nExp < Ccert - Cnet := by
      dsimp [beta0, a0, Ccert, Cnet]
      have h1a : 1 + (P.a0N : ℝ) / P.a0D = ((P.a0D + P.a0N : ℤ) : ℝ) / P.a0D := by
        push_cast; field_simp [ne_of_gt ha0DR]
      rw [h1a, div_pow, ← sub_div, div_mul_div_comm, div_lt_div_iff₀ (by positivity) hMR]
      have hI : (P.beta0N : ℝ) * ((P.a0D + P.a0N : ℤ) : ℝ) ^ nExp * P.M <
          ((P.CcertN : ℝ) - P.CnetN) * P.beta0D * (P.a0D : ℝ) ^ nExp := by exact_mod_cast hfee
      linarith only [hI]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hbeta0_pos)
    linarith only [hmul, hfeeR]
  ·
    intro x y
    set S : ℝ := x + y
    set Z : ℝ := (x - y) / 2
    have hpoly_eq : Ccert + schur2Poly A_v B_v b_v x y = Ffn Ccert A_v B_v b_v S - Lfn B_v b_v S * Z ^ 2 := by
      dsimp [schur2Poly, Ffn, Lfn, S, Z]; ring
    have hact1_eq : x + th * y = ((1 + th) / 2) * S + (1 - th) * Z := by dsimp [S, Z]; ring
    have hact2_eq : y + th * x = ((1 + th) / 2) * S + (1 - th) * (-Z) := by dsimp [S, Z]; ring
    suffices hmain : ∀ Z' : ℝ,
        Ffn Ccert A_v B_v b_v S - Lfn B_v b_v S * Z' ^ 2 ≤
          Real.exp (((1 + th) / 2) * S + (1 - th) * Z') + beta0 * Real.exp (-a0 * S) ∧
        Ffn Ccert A_v B_v b_v S - Lfn B_v b_v S * Z' ^ 2 ≤
          h_v * Real.exp (t_v * S) + beta0 * Real.exp (-a0 * S) by
      have hZ := hmain Z
      have hnZ := hmain (-Z)
      rw [neg_sq] at hnZ
      rw [hpoly_eq, hact1_eq, hact2_eq]
      exact ⟨hZ.1, hnZ.1, hZ.2⟩
    intro Z'
    have hLnn : 0 ≤ Lfn B_v b_v S := mul_nonneg (le_of_lt hparams.2.2.2.2.2.2.2.2.2.2.2.2.1) (Even.pow_nonneg ⟨8, rfl⟩ _)
    have hLZnn : 0 ≤ Lfn B_v b_v S * Z' ^ 2 := mul_nonneg hLnn (sq_nonneg Z')
    have hbuf_pos : 0 < beta0 * Real.exp (-a0 * S) := mul_pos hparams.2.2.2.2.2.2.2.2.2.2.1 (Real.exp_pos _)
    by_cases hleft : S ≤ (P.Slo : ℝ)
    · exact schur2_left_tail P hM ha0D hb0D hV0pos hbV0 hCAlo ha0V0 hLeftTail
        hparams.2.2.2.2.1 hparams.2.2.2.2.2.2.2.2.2.2.1 hparams.2.2.2.2.2.2.2.2.2.2.2.1
        hparams.2.2.2.2.2.2.2.2.2.2.2.2.1 hparams.2.2.2.2.2.2.2.2.2.2.2.2.2.1 S Z' hleft
    · push Not at hleft
      by_cases hright : (P.Shi : ℝ) ≤ S
      · exact schur2_right_tail P hM hthD htD hhD hShi1 hRightZ halpPos halpShi (by simpa [mul_comm] using halpLeT) hRightTail
          hparams.2.1 hparams.2.2.2.2.1 hparams.2.2.2.2.2.1 hparams.2.2.2.2.2.2.2.2.2.2.1
          hparams.2.2.2.2.2.2.2.2.2.2.2.1 hparams.2.2.2.2.2.2.2.2.2.2.2.2.1
          hparams.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (lt_trans hparams.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hparams.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
          S Z' hright
      ·
        push Not at hright
        have hmid := checkStripChunk2_sound P hM hBN hthD htD hhD hhN strips P.Slo 1 P.Shi 1
          hne one_pos one_pos hcov S Z' (by simpa using le_of_lt hleft) (by simpa using le_of_lt hright)
        exact ⟨by linarith only [hmid.1, hbuf_pos], by linarith only [hmid.2, hbuf_pos]⟩

end ThreeColorDiagonalRamseyImpl
