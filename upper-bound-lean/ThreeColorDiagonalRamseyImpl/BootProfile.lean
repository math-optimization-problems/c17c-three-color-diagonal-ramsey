module

public import ThreeColorDiagonalRamseyImpl.Elementary
public import ThreeColorDiagonalRamseyImpl.OneWalk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import ThreeColorDiagonalRamseyImpl.SchurTwoData


namespace ThreeColorDiagonalRamseyImpl


@[expose] public def DBOOT : ℤ := 10000000000

@[expose] public def DFBOOT : ℤ := 100000000000000

@[expose] public def DEXP_B : ℤ := 1152921504606846976

public structure BootRow where
  uPrevN : ℤ
  uN : ℤ
  fPrevN : ℤ
  fCurN : ℤ
  sN : ℤ
  JN : ℤ
  PN : ℤ
  KN : ℤ
  yN : ℤ
  zN : ℤ
  pN : ℤ
  lpN : ℤ
  l1yN : ℤ
  lyN : ℤ
  lmN : ℤ
  lnN : ℤ
  bUbN : ℤ
  isElem : Bool
  deriving Repr

@[expose] public def checkBootInit (A0N S0N u0N f0N : ℤ) : Bool :=
  let eA := expLB A0N DBOOT 12 DEXP_B
  let eS := expLB S0N DBOOT 12 DEXP_B
  (0 < A0N) && (0 < S0N) && (u0N == 200000000) &&
  (f0N == A0N * 10000 + S0N * (u0N / 1000000)) &&
  (0 < eA) && (0 < eS) &&
  (DEXP_B * eS + DEXP_B * eA ≤ eA * eS)

@[expose] public def checkBootTail10 (PN KN : ℤ) : Bool :=
  let eK := expLB KN DBOOT 12 DEXP_B
  let ePK := expLB (PN + 10 * KN) DBOOT 12 DEXP_B
  (11 * DEXP_B < 10 * eK) &&
  (11 * 25937424601 * DEXP_B < 10000000000 * ePK)

@[expose] public def checkBootDomSites (PN KN : ℤ) : List (ℤ × ℤ) → Bool
  | [] => true
  | (uN, fN) :: rest =>
      (fN * DBOOT ≤ PN * DFBOOT + KN * uN * 10000) && checkBootDomSites PN KN rest

@[expose] public def checkBootRow (sites : List (ℤ × ℤ)) (r : BootRow) : Bool :=
  let D := DBOOT
  let E := DEXP_B
  let domOk := (0 < r.uPrevN) && (r.uPrevN < r.uN) && (r.uN ≤ 10 * D) &&
    (0 < r.sN) && (0 < r.JN) && (0 < r.PN) && (0 < r.KN) &&
    (0 < r.yN) && (r.yN < D) && (0 < r.zN) && (r.zN < D) &&
    (0 < r.pN) && (r.pN < D) &&
    (r.fCurN * D == r.fPrevN * D + r.sN * (r.uN - r.uPrevN) * 10000)
  let pOk := D * E < (D - r.pN) * expLB r.sN D 12 E
  let eNegLp := expLB (-r.lpN) D 12 E
  let eNegL1y := expLB (-r.l1yN) D 12 E
  let eNegLy := expLB (-r.lyN) D 12 E
  let eLm := expLB r.lmN D 12 E
  let eLn := expLB r.lnN D 12 E
  let logsOk :=
    (0 < eNegLp) && (D * E ≤ r.pN * eNegLp) &&
    (0 < eNegL1y) && (D * E ≤ (D - r.yN) * eNegL1y) &&
    (0 < eNegLy) && (D * E ≤ r.yN * eNegLy) &&
    ((r.pN * (D - r.zN) + r.zN * D) * E ≤ r.pN * D * eLm) &&
    ((D - r.zN) * E ≤ D * eLn)
  let o1aOk := (-r.l1yN * r.zN + r.yN * (D - r.zN)) * D < r.JN * (r.PN + r.lpN) * r.zN
  let divNum := (r.pN * D + (D - r.pN) * r.zN) * r.lmN + (D - r.pN) * (D - r.zN) * r.lnN
  let bUbOk := (-r.lyN * D * D - (D - r.zN) * (D - r.yN) * D) * D + r.JN * divNum < r.bUbN * D * D * D
  let end0Ok := (r.JN * (r.PN * DFBOOT + r.KN * r.uPrevN * 10000) + r.bUbN * r.uPrevN * 10000 * D) <
    (D + r.JN) * r.fPrevN * D
  let end1Ok := (r.JN * (r.PN * DFBOOT + r.KN * r.uN * 10000) + r.bUbN * r.uN * 10000 * D) <
    (D + r.JN) * r.fCurN * D
  let pkOk :=
    if r.isElem then
      let eP := expLB r.PN D 12 E
      let eK := expLB r.KN D 12 E
      (0 < eP) && (0 < eK) && (E * eK + E * eP ≤ eP * eK)
    else
      checkBootTail10 r.PN r.KN && checkBootDomSites r.PN r.KN sites
  domOk && pOk && logsOk && o1aOk && bUbOk && end0Ok && end1Ok && pkOk

@[expose] public def checkBootChunk (sites : List (ℤ × ℤ)) :
    ℤ → ℤ → ℤ → List BootRow → Option (ℤ × ℤ × ℤ)
  | uCur, fCur, sPrev, [] => some (uCur, fCur, sPrev)
  | uCur, fCur, sPrev, r :: rest =>
      if (r.uPrevN == uCur) && (r.fPrevN == fCur) && (r.sN ≤ sPrev) && checkBootRow sites r then
        checkBootChunk sites r.uN r.fCurN r.sN rest
      else none

@[expose] public def sitesFromRows (A0N u0N f0N : ℤ) (rows : List BootRow) : List (ℤ × ℤ) :=
  (0, A0N * 10000) :: (u0N, f0N) :: rows.map fun r => (r.uN, r.fCurN)

@[expose] public noncomputable def evalBootRowsGo (A0N S0N : ℤ) (t : ℝ) : List BootRow → ℝ
  | [] => (A0N : ℝ) / DBOOT + ((S0N : ℝ) / DBOOT) * t
  | r :: rest =>
      if t ≤ (r.uN : ℝ) / DBOOT then
        (r.fPrevN : ℝ) / DFBOOT + ((r.sN : ℝ) / DBOOT) * (t - (r.uPrevN : ℝ) / DBOOT)
      else evalBootRowsGo A0N S0N t rest

@[expose] public noncomputable def evalBootRows (A0N S0N u0N : ℤ) (rows : List BootRow) (t : ℝ) : ℝ :=
  if t ≤ (u0N : ℝ) / DBOOT then
    (A0N : ℝ) / DBOOT + ((S0N : ℝ) / DBOOT) * t
  else
    evalBootRowsGo A0N S0N t rows


private lemma checkBootInit_sound {A0N S0N u0N f0N : ℤ} (h : checkBootInit A0N S0N u0N f0N = true) :
    0 < (A0N : ℝ) / DBOOT ∧ 0 < (S0N : ℝ) / DBOOT ∧
    u0N = 200000000 ∧
    (f0N : ℝ) / DFBOOT = (A0N : ℝ) / DBOOT + ((S0N : ℝ) / DBOOT) * ((u0N : ℝ) / DBOOT) ∧
    Real.exp (-((A0N : ℝ) / DBOOT)) + Real.exp (-((S0N : ℝ) / DBOOT)) ≤ 1 := by
  unfold checkBootInit at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hA0, hS0⟩, hu0⟩, hf0⟩, heA⟩, heS⟩, hsum⟩
  have hDR : (0 : ℝ) < DBOOT := by unfold DBOOT; norm_num
  have hDFR : (0 : ℝ) < DFBOOT := by unfold DFBOOT; norm_num
  have hER : (0 : ℝ) < DEXP_B := by unfold DEXP_B; norm_num
  have h1 : (f0N : ℝ) / DFBOOT = (A0N : ℝ) / DBOOT + ((S0N : ℝ) / DBOOT) * ((u0N : ℝ) / DBOOT) := by
    have hfR : (f0N : ℝ) = (A0N : ℝ) * 10000 + (S0N : ℝ) * ((u0N / 1000000 : ℤ) : ℝ) := by exact_mod_cast hf0
    have hu_div : ((u0N / 1000000 : ℤ) : ℝ) = (u0N : ℝ) / 1000000 := by subst hu0; norm_num
    rw [hfR, hu_div]; unfold DFBOOT DBOOT; field_simp; ring
  have h2 : Real.exp (-((A0N : ℝ) / DBOOT)) + Real.exp (-((S0N : ℝ) / DBOOT)) ≤ 1 := by
    have ha := expLB_div_le_exp A0N DBOOT 12 DEXP_B (by unfold DBOOT; norm_num) (by unfold DEXP_B; norm_num)
    have hs := expLB_div_le_exp S0N DBOOT 12 DEXP_B (by unfold DBOOT; norm_num) (by unfold DEXP_B; norm_num)
    have heAR : (0 : ℝ) < expLB A0N DBOOT 12 DEXP_B := by exact_mod_cast heA
    have heSR : (0 : ℝ) < expLB S0N DBOOT 12 DEXP_B := by exact_mod_cast heS
    have hinvA : Real.exp (-((A0N : ℝ) / DBOOT)) ≤ DEXP_B / (expLB A0N DBOOT 12 DEXP_B : ℝ) := by
      rw [Real.exp_neg, le_div_iff₀ heAR, inv_mul_le_iff₀ (Real.exp_pos _)]
      have := (div_le_iff₀ hER).mp ha; linarith
    have hinvS : Real.exp (-((S0N : ℝ) / DBOOT)) ≤ DEXP_B / (expLB S0N DBOOT 12 DEXP_B : ℝ) := by
      rw [Real.exp_neg, le_div_iff₀ heSR, inv_mul_le_iff₀ (Real.exp_pos _)]
      have := (div_le_iff₀ hER).mp hs; linarith
    have hsumR : (DEXP_B : ℝ) * expLB S0N DBOOT 12 DEXP_B + (DEXP_B : ℝ) * expLB A0N DBOOT 12 DEXP_B ≤
        (expLB A0N DBOOT 12 DEXP_B : ℝ) * expLB S0N DBOOT 12 DEXP_B := by exact_mod_cast hsum
    have hadd : DEXP_B / (expLB A0N DBOOT 12 DEXP_B : ℝ) + DEXP_B / (expLB S0N DBOOT 12 DEXP_B : ℝ) ≤ 1 := by
      rw [div_add_div _ _ (ne_of_gt heAR) (ne_of_gt heSR), div_le_one (mul_pos heAR heSR)]
      linarith
    linarith
  exact ⟨div_pos (by exact_mod_cast hA0) hDR, div_pos (by exact_mod_cast hS0) hDR, hu0, h1, h2⟩

private lemma checkBootTail10_sound {PN KN : ℤ} (h : checkBootTail10 PN KN = true) :
    Real.log (11 / 10 : ℝ) < (KN : ℝ) / DBOOT ∧
    Real.log (11 : ℝ) + 10 * Real.log (11 / 10 : ℝ) < (PN : ℝ) / DBOOT + 10 * ((KN : ℝ) / DBOOT) := by
  unfold checkBootTail10 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hK, hPK⟩
  have hDR : (0 : ℝ) < DBOOT := by unfold DBOOT; norm_num
  have hER : (0 : ℝ) < DEXP_B := by unfold DEXP_B; norm_num
  have heK := expLB_div_le_exp KN DBOOT 12 DEXP_B (by unfold DBOOT; norm_num) (by unfold DEXP_B; norm_num)
  have hePK := expLB_div_le_exp (PN + 10 * KN) DBOOT 12 DEXP_B (by unfold DBOOT; norm_num) (by unfold DEXP_B; norm_num)
  have hK1 : (11 / 10 : ℝ) < Real.exp ((KN : ℝ) / DBOOT) := by
    have hI : (11 : ℝ) * DEXP_B < 10 * (expLB KN DBOOT 12 DEXP_B : ℝ) := by exact_mod_cast hK
    have hlt : (11 / 10 : ℝ) < (expLB KN DBOOT 12 DEXP_B : ℝ) / DEXP_B := by
      rw [div_lt_div_iff₀ (by norm_num) hER]; linarith
    linarith
  have hPK1 : (11 : ℝ) * (11 / 10 : ℝ) ^ 10 < Real.exp ((PN : ℝ) / DBOOT + 10 * ((KN : ℝ) / DBOOT)) := by
    have hI : (11 : ℝ) * 25937424601 * DEXP_B < 10000000000 * (expLB (PN + 10 * KN) DBOOT 12 DEXP_B : ℝ) := by
      exact_mod_cast hPK
    have harg : ((PN + 10 * KN : ℤ) : ℝ) / DBOOT = (PN : ℝ) / DBOOT + 10 * ((KN : ℝ) / DBOOT) := by
      push_cast; ring
    rw [harg] at hePK
    have hnum : (11 : ℝ) * (11 / 10 : ℝ) ^ 10 = 11 * 25937424601 / 10000000000 := by norm_num
    rw [hnum]
    have hlt : (11 * 25937424601 / 10000000000 : ℝ) < (expLB (PN + 10 * KN) DBOOT 12 DEXP_B : ℝ) / DEXP_B := by
      rw [div_lt_div_iff₀ (by norm_num) hER]; linarith
    linarith
  constructor
  · have := Real.log_lt_log (by norm_num) hK1; rwa [Real.log_exp] at this
  · have := Real.log_lt_log (by positivity) hPK1
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    simpa using this

private lemma checkBootDomSites_sound {PN KN : ℤ} {sites : List (ℤ × ℤ)}
    (h : checkBootDomSites PN KN sites = true) :
    ∀ p ∈ sites, (p.2 : ℝ) / DFBOOT ≤ (PN : ℝ) / DBOOT + ((KN : ℝ) / DBOOT) * ((p.1 : ℝ) / DBOOT) := by
  induction sites with
  | nil => intro _ hp; cases hp
  | cons hd tl ih =>
    unfold checkBootDomSites at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · have hI : (p.2 : ℝ) * DBOOT ≤ (PN : ℝ) * DFBOOT + (KN : ℝ) * p.1 * 10000 := by exact_mod_cast h.1
      have hDR : (0 : ℝ) < DBOOT := by unfold DBOOT; norm_num
      have hDFR : (0 : ℝ) < DFBOOT := by unfold DFBOOT; norm_num
      have hscale : (DFBOOT : ℝ) = DBOOT * 10000 := by unfold DFBOOT DBOOT; norm_num
      rw [div_le_iff₀ hDFR]
      have hmul : ((PN : ℝ) / DBOOT + ((KN : ℝ) / DBOOT) * ((p.1 : ℝ) / DBOOT)) * DFBOOT =
          ((PN : ℝ) * DFBOOT + (KN : ℝ) * p.1 * 10000) / DBOOT := by
        rw [hscale]; field_simp [ne_of_gt hDR]
      rw [hmul, le_div_iff₀ hDR]; exact hI
    · exact ih h.2 p htl

private lemma checkBootRow_sound {sites : List (ℤ × ℤ)} {r : BootRow}
    (h : checkBootRow sites r = true) :
    let u0 : ℝ := (r.uPrevN : ℝ) / DBOOT
    let u1 : ℝ := (r.uN : ℝ) / DBOOT
    let f0 : ℝ := (r.fPrevN : ℝ) / DFBOOT
    let f1 : ℝ := (r.fCurN : ℝ) / DFBOOT
    let s : ℝ := (r.sN : ℝ) / DBOOT
    let J : ℝ := (r.JN : ℝ) / DBOOT
    let P : ℝ := (r.PN : ℝ) / DBOOT
    let K : ℝ := (r.KN : ℝ) / DBOOT
    let y : ℝ := (r.yN : ℝ) / DBOOT
    let z : ℝ := (r.zN : ℝ) / DBOOT
    let p : ℝ := (r.pN : ℝ) / DBOOT
    let bUb : ℝ := (r.bUbN : ℝ) / DBOOT
    (0 < u0 ∧ u0 < u1 ∧ u1 ≤ 10 ∧ 0 < s ∧ 0 < J ∧ 0 < P ∧ 0 < K ∧
     0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1 ∧ 0 < p ∧ p < 1 ∧
     f1 = f0 + s * (u1 - u0) ∧
     p < 1 - Real.exp (-s)) ∧
    (-Real.log (1 - y) + y * (1 - z) / z < J * (P + Real.log p)) ∧
    (-Real.log y - (1 - z) * (1 - y) + J * divK p z < bUb) ∧
    (∀ t : ℝ, u0 ≤ t → t ≤ u1 →
      J * (P + K * t) + bUb * t < (1 + J) * (f0 + s * (t - u0))) ∧
    ((Real.exp (-P) + Real.exp (-K) ≤ 1) ∨
     (Real.log (11 / 10 : ℝ) < K ∧ Real.log (11 : ℝ) + 10 * Real.log (11 / 10 : ℝ) < P + 10 * K ∧
      ∀ q ∈ sites, (q.2 : ℝ) / DFBOOT ≤ P + K * ((q.1 : ℝ) / DBOOT))) := by
  intro u0 u1 f0 f1 s J P K y z p bUb
  unfold checkBootRow at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hdom, hpOk⟩, hlogs⟩, ho1a⟩, hbUb⟩, hend0⟩, hend1⟩, hpk⟩
  rcases hdom with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu0, hu01⟩, hu10⟩, hs⟩, hJ⟩, hP⟩, hK⟩, hy0⟩, hy1⟩, hz0⟩, hz1⟩, hp0⟩, hp1⟩, hfcur⟩
  rcases hlogs with ⟨⟨⟨⟨⟨⟨⟨heLp, hLp⟩, heL1y⟩, hL1y⟩, heLy⟩, hLy⟩, hLm⟩, hLn⟩
  have hD : (0 : ℤ) < DBOOT := by unfold DBOOT; norm_num
  have hDR : (0 : ℝ) < DBOOT := by exact_mod_cast hD
  have hDFR : (0 : ℝ) < DFBOOT := by unfold DFBOOT; norm_num
  have hE : (0 : ℤ) < DEXP_B := by unfold DEXP_B; norm_num
  have hER : (0 : ℝ) < DEXP_B := by exact_mod_cast hE
  have hscale : (DFBOOT : ℝ) = DBOOT * 10000 := by unfold DFBOOT DBOOT; norm_num
  have hpR0 : 0 < p := div_pos (by exact_mod_cast hp0) hDR
  have hpR1 : p < 1 := (div_lt_one hDR).mpr (by exact_mod_cast hp1)
  have hyR0 : 0 < y := div_pos (by exact_mod_cast hy0) hDR
  have hyR1 : y < 1 := (div_lt_one hDR).mpr (by exact_mod_cast hy1)
  have hzR0 : 0 < z := div_pos (by exact_mod_cast hz0) hDR
  have hzR1 : z < 1 := (div_lt_one hDR).mpr (by exact_mod_cast hz1)
  have hJR0 : 0 < J := div_pos (by exact_mod_cast hJ) hDR
  have hf1_eq : f1 = f0 + s * (u1 - u0) := by
    have hI : (r.fCurN : ℝ) * DBOOT = (r.fPrevN : ℝ) * DBOOT + (r.sN : ℝ) * ((r.uN : ℝ) - r.uPrevN) * 10000 := by
      exact_mod_cast hfcur
    dsimp [f1, f0, s, u1, u0]; rw [hscale]; field_simp [ne_of_gt hDR]; linarith
  have hp_lt_exp : p < 1 - Real.exp (-s) := by
    have hes := expLB_div_le_exp r.sN DBOOT 12 DEXP_B hD hE
    have hI : (DBOOT : ℝ) * DEXP_B < ((DBOOT : ℝ) - r.pN) * (expLB r.sN DBOOT 12 DEXP_B : ℝ) := by exact_mod_cast hpOk
    have h1p : 0 < 1 - p := sub_pos.mpr hpR1
    have h1 : 1 < (1 - p) * ((expLB r.sN DBOOT 12 DEXP_B : ℝ) / DEXP_B) := by
      dsimp [p]; rw [one_sub_div (ne_of_gt hDR), div_mul_div_comm, one_lt_div (mul_pos hDR hER)]; exact hI
    have h2 : 1 < (1 - p) * Real.exp s := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hes (le_of_lt h1p))
    have h3 : Real.exp (-s) < 1 - p := by
      rw [Real.exp_neg]; exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos s)).mpr (by linarith)
    linarith
  have hlp_le : (r.lpN : ℝ) / DBOOT ≤ Real.log p :=
    le_log_of_expLB hpR0 r.lpN DBOOT 12 DEXP_B hD hE heLp (by
      dsimp [p]; rw [div_mul_eq_mul_div, le_div_iff₀ hDR]; exact_mod_cast hLp)
  have hl1y_le : (r.l1yN : ℝ) / DBOOT ≤ Real.log (1 - y) :=
    le_log_of_expLB (sub_pos.mpr hyR1) r.l1yN DBOOT 12 DEXP_B hD hE heL1y (by
      dsimp [y]; rw [one_sub_div (ne_of_gt hDR), div_mul_eq_mul_div, le_div_iff₀ hDR]; exact_mod_cast hL1y)
  have hly_le : (r.lyN : ℝ) / DBOOT ≤ Real.log y :=
    le_log_of_expLB hyR0 r.lyN DBOOT 12 DEXP_B hD hE heLy (by
      dsimp [y]; rw [div_mul_eq_mul_div, le_div_iff₀ hDR]; exact_mod_cast hLy)
  have hm0_pos : 0 < 1 - z + z / p := by
    have : p * (1 - z + z / p) = p * (1 - z) + z := by field_simp [ne_of_gt hpR0]
    nlinarith only [this, hpR0, hzR0, mul_pos hpR0 (sub_pos.mpr hzR1)]
  have hlm_ge : Real.log (1 - z + z / p) ≤ (r.lmN : ℝ) / DBOOT :=
    log_le_of_expLB hm0_pos r.lmN DBOOT 12 DEXP_B hD hE (by
      have heq : 1 - z + z / p = ((r.pN : ℝ) * (DBOOT - r.zN) + r.zN * DBOOT) / ((r.pN : ℝ) * DBOOT) := by
        dsimp [p, z]; field_simp [ne_of_gt hDR, show (r.pN : ℝ) ≠ 0 by exact_mod_cast hp0.ne']
      rw [heq, div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by exact_mod_cast hp0) hDR)]
      have hI : ((r.pN : ℝ) * (DBOOT - r.zN) + r.zN * DBOOT) * DEXP_B ≤
          (r.pN : ℝ) * DBOOT * (expLB r.lmN DBOOT 12 DEXP_B : ℝ) := by exact_mod_cast hLm
      linarith only [hI])
  have hln_ge : Real.log (1 - z) ≤ (r.lnN : ℝ) / DBOOT :=
    log_le_of_expLB (sub_pos.mpr hzR1) r.lnN DBOOT 12 DEXP_B hD hE (by
      dsimp [z]; rw [one_sub_div (ne_of_gt hDR), div_mul_eq_mul_div, div_le_iff₀ hDR]
      have hI : ((DBOOT : ℝ) - r.zN) * DEXP_B ≤ DBOOT * (expLB r.lnN DBOOT 12 DEXP_B : ℝ) := by exact_mod_cast hLn
      linarith only [hI])
  have ho1aR : -Real.log (1 - y) + y * (1 - z) / z < J * (P + Real.log p) := by
    have hI : (-(r.l1yN : ℝ) * r.zN + r.yN * (DBOOT - r.zN)) * DBOOT <
        (r.JN : ℝ) * (r.PN + r.lpN) * r.zN := by exact_mod_cast ho1a
    have hstep : -((r.l1yN : ℝ) / DBOOT) + y * (1 - z) / z < J * (P + (r.lpN : ℝ) / DBOOT) := by
      dsimp [y, z, J, P]
      have hzNpos : (0 : ℝ) < r.zN := by exact_mod_cast hz0
      have hl : -((r.l1yN : ℝ) / DBOOT) + ((r.yN : ℝ) / DBOOT) * (1 - (r.zN : ℝ) / DBOOT) / ((r.zN : ℝ) / DBOOT) =
          (-(r.l1yN : ℝ) * r.zN + r.yN * (DBOOT - r.zN)) / (DBOOT * r.zN) := by
        field_simp [ne_of_gt hDR, ne_of_gt hzNpos]
      have hr : ((r.JN : ℝ) / DBOOT) * ((r.PN : ℝ) / DBOOT + (r.lpN : ℝ) / DBOOT) =
          ((r.JN : ℝ) * (r.PN + r.lpN)) / (DBOOT * DBOOT) := by ring
      rw [hl, hr, div_lt_div_iff₀ (mul_pos hDR hzNpos) (mul_pos hDR hDR)]
      have hm := mul_lt_mul_of_pos_right hI hDR
      linarith only [hm]
    have hmJ := mul_le_mul_of_nonneg_left hlp_le (le_of_lt hJR0)
    linarith only [hl1y_le, hstep, hmJ]
  have hbUbR : -Real.log y - (1 - z) * (1 - y) + J * divK p z < bUb := by
    rw [divK_def, ite_eq_right (fun h1 => absurd h1 (ne_of_lt hpR1))]
    have hdiv_le : (p + (1 - p) * z) * Real.log (1 - z + z / p) + (1 - p) * (1 - z) * Real.log (1 - z) ≤
        (p + (1 - p) * z) * ((r.lmN : ℝ) / DBOOT) + (1 - p) * (1 - z) * ((r.lnN : ℝ) / DBOOT) := by
      have hw1 : 0 ≤ p + (1 - p) * z := by nlinarith only [hpR0, hpR1, hzR0]
      have hw2 : 0 ≤ (1 - p) * (1 - z) := by nlinarith only [hpR1, hzR1]
      have h1 := mul_le_mul_of_nonneg_left hlm_ge hw1
      have h2 := mul_le_mul_of_nonneg_left hln_ge hw2
      linarith only [h1, h2]
    have hI : (-(r.lyN : ℝ) * DBOOT * DBOOT - (DBOOT - r.zN) * (DBOOT - r.yN) * DBOOT) * DBOOT +
        (r.JN : ℝ) * (((r.pN : ℝ) * DBOOT + (DBOOT - r.pN) * r.zN) * r.lmN + (DBOOT - r.pN) * (DBOOT - r.zN) * r.lnN) <
        (r.bUbN : ℝ) * DBOOT * DBOOT * DBOOT := by exact_mod_cast hbUb
    have hstep : -((r.lyN : ℝ) / DBOOT) - (1 - z) * (1 - y) +
        J * ((p + (1 - p) * z) * ((r.lmN : ℝ) / DBOOT) + (1 - p) * (1 - z) * ((r.lnN : ℝ) / DBOOT)) < bUb := by
      dsimp [y, z, p, J, bUb]
      have hD4 : (0 : ℝ) < DBOOT ^ 4 := pow_pos hDR 4
      have hmul := div_lt_div_of_pos_right hI hD4
      have hl : ((-(r.lyN : ℝ) * DBOOT * DBOOT - (DBOOT - r.zN) * (DBOOT - r.yN) * DBOOT) * DBOOT +
          (r.JN : ℝ) * (((r.pN : ℝ) * DBOOT + (DBOOT - r.pN) * r.zN) * r.lmN + (DBOOT - r.pN) * (DBOOT - r.zN) * r.lnN)) / DBOOT ^ 4 =
          -((r.lyN : ℝ) / DBOOT) - (1 - (r.zN : ℝ) / DBOOT) * (1 - (r.yN : ℝ) / DBOOT) +
          ((r.JN : ℝ) / DBOOT) * ((((r.pN : ℝ) / DBOOT) + (1 - (r.pN : ℝ) / DBOOT) * ((r.zN : ℝ) / DBOOT)) * ((r.lmN : ℝ) / DBOOT) +
          (1 - (r.pN : ℝ) / DBOOT) * (1 - (r.zN : ℝ) / DBOOT) * ((r.lnN : ℝ) / DBOOT)) := by
        field_simp [ne_of_gt hDR]
      have hr : ((r.bUbN : ℝ) * DBOOT * DBOOT * DBOOT) / DBOOT ^ 4 = (r.bUbN : ℝ) / DBOOT := by
        field_simp [ne_of_gt hDR]
      linarith only [hmul, hl, hr]
    have hmJ := mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hJR0)
    linarith only [hly_le, hmJ, hstep]
  have hend : ∀ t : ℝ, u0 ≤ t → t ≤ u1 → J * (P + K * t) + bUb * t < (1 + J) * (f0 + s * (t - u0)) := by
    have he0 : J * (P + K * u0) + bUb * u0 < (1 + J) * f0 := by
      have hI : (r.JN : ℝ) * ((r.PN : ℝ) * DFBOOT + (r.KN : ℝ) * r.uPrevN * 10000) +
          (r.bUbN : ℝ) * r.uPrevN * 10000 * DBOOT < ((DBOOT : ℝ) + r.JN) * r.fPrevN * DBOOT := by exact_mod_cast hend0
      have hden : (0 : ℝ) < DBOOT * DBOOT * DFBOOT := mul_pos (mul_pos hDR hDR) hDFR
      have hdiv := div_lt_div_of_pos_right hI hden
      dsimp [J, P, K, u0, bUb, f0]
      have hl : ((r.JN : ℝ) * ((r.PN : ℝ) * DFBOOT + (r.KN : ℝ) * r.uPrevN * 10000) +
          (r.bUbN : ℝ) * r.uPrevN * 10000 * DBOOT) / (DBOOT * DBOOT * DFBOOT) =
          ((r.JN : ℝ) / DBOOT) * ((r.PN : ℝ) / DBOOT + ((r.KN : ℝ) / DBOOT) * ((r.uPrevN : ℝ) / DBOOT)) +
          ((r.bUbN : ℝ) / DBOOT) * ((r.uPrevN : ℝ) / DBOOT) := by
        rw [hscale]; field_simp [ne_of_gt hDR]
      have hr : (((DBOOT : ℝ) + r.JN) * r.fPrevN * DBOOT) / (DBOOT * DBOOT * DFBOOT) =
          (1 + (r.JN : ℝ) / DBOOT) * ((r.fPrevN : ℝ) / DFBOOT) := by
        rw [hscale]; field_simp [ne_of_gt hDR]
      linarith only [hdiv, hl, hr]
    have he1 : J * (P + K * u1) + bUb * u1 < (1 + J) * f1 := by
      have hI : (r.JN : ℝ) * ((r.PN : ℝ) * DFBOOT + (r.KN : ℝ) * r.uN * 10000) +
          (r.bUbN : ℝ) * r.uN * 10000 * DBOOT < ((DBOOT : ℝ) + r.JN) * r.fCurN * DBOOT := by exact_mod_cast hend1
      have hden : (0 : ℝ) < DBOOT * DBOOT * DFBOOT := mul_pos (mul_pos hDR hDR) hDFR
      have hdiv := div_lt_div_of_pos_right hI hden
      dsimp [J, P, K, u1, bUb, f1]
      have hl : ((r.JN : ℝ) * ((r.PN : ℝ) * DFBOOT + (r.KN : ℝ) * r.uN * 10000) +
          (r.bUbN : ℝ) * r.uN * 10000 * DBOOT) / (DBOOT * DBOOT * DFBOOT) =
          ((r.JN : ℝ) / DBOOT) * ((r.PN : ℝ) / DBOOT + ((r.KN : ℝ) / DBOOT) * ((r.uN : ℝ) / DBOOT)) +
          ((r.bUbN : ℝ) / DBOOT) * ((r.uN : ℝ) / DBOOT) := by
        rw [hscale]; field_simp [ne_of_gt hDR]
      have hr : (((DBOOT : ℝ) + r.JN) * r.fCurN * DBOOT) / (DBOOT * DBOOT * DFBOOT) =
          (1 + (r.JN : ℝ) / DBOOT) * ((r.fCurN : ℝ) / DFBOOT) := by
        rw [hscale]; field_simp [ne_of_gt hDR]
      linarith only [hdiv, hl, hr]
    intro t ht0 ht1
    have hdu : 0 < u1 - u0 := sub_pos.mpr (div_lt_div_of_pos_right (by exact_mod_cast hu01) hDR)
    set lam : ℝ := (t - u0) / (u1 - u0)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht0) (le_of_lt hdu)
    have hlam1 : lam ≤ 1 := (div_le_one hdu).mpr (by linarith only [ht1])
    have ht_eq : t = (1 - lam) * u0 + lam * u1 := by dsimp [lam]; field_simp [ne_of_gt hdu]; ring
    have hf_eq : f0 + s * (t - u0) = (1 - lam) * f0 + lam * f1 := by
      rw [hf1_eq]; dsimp [lam]; field_simp [ne_of_gt hdu]; ring
    rw [hf_eq]
    have hlinL : J * (P + K * t) + bUb * t =
        (1 - lam) * (J * (P + K * u0) + bUb * u0) + lam * (J * (P + K * u1) + bUb * u1) := by
      rw [ht_eq]; ring
    rw [hlinL]
    rcases eq_or_lt_of_le hlam0 with h0 | h0
    · rw [← h0]; linarith only [he0]
    · nlinarith only [h0, hlam1, he0, he1]
  have hpkR : (Real.exp (-P) + Real.exp (-K) ≤ 1) ∨
      (Real.log (11 / 10 : ℝ) < K ∧ Real.log (11 : ℝ) + 10 * Real.log (11 / 10 : ℝ) < P + 10 * K ∧
       ∀ q ∈ sites, (q.2 : ℝ) / DFBOOT ≤ P + K * ((q.1 : ℝ) / DBOOT)) := by
    cases his : r.isElem
    · rw [his] at hpk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpk
      have ht := checkBootTail10_sound hpk.1
      have hd := checkBootDomSites_sound hpk.2
      exact Or.inr ⟨ht.1, ht.2, hd⟩
    · rw [his] at hpk; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpk
      rcases hpk with ⟨⟨heP, heK⟩, hsum⟩
      have hP_lb := expLB_div_le_exp r.PN DBOOT 12 DEXP_B hD hE
      have hK_lb := expLB_div_le_exp r.KN DBOOT 12 DEXP_B hD hE
      have hePR : (0 : ℝ) < expLB r.PN DBOOT 12 DEXP_B := by exact_mod_cast heP
      have heKR : (0 : ℝ) < expLB r.KN DBOOT 12 DEXP_B := by exact_mod_cast heK
      have hinvP : Real.exp (-P) ≤ DEXP_B / (expLB r.PN DBOOT 12 DEXP_B : ℝ) := by
        dsimp [P]; rw [Real.exp_neg, le_div_iff₀ hePR, inv_mul_le_iff₀ (Real.exp_pos _)]
        have := (div_le_iff₀ hER).mp hP_lb; linarith
      have hinvK : Real.exp (-K) ≤ DEXP_B / (expLB r.KN DBOOT 12 DEXP_B : ℝ) := by
        dsimp [K]; rw [Real.exp_neg, le_div_iff₀ heKR, inv_mul_le_iff₀ (Real.exp_pos _)]
        have := (div_le_iff₀ hER).mp hK_lb; linarith
      have hsumR : (DEXP_B : ℝ) * expLB r.KN DBOOT 12 DEXP_B + (DEXP_B : ℝ) * expLB r.PN DBOOT 12 DEXP_B ≤
          (expLB r.PN DBOOT 12 DEXP_B : ℝ) * expLB r.KN DBOOT 12 DEXP_B := by exact_mod_cast hsum
      have hadd : DEXP_B / (expLB r.PN DBOOT 12 DEXP_B : ℝ) + DEXP_B / (expLB r.KN DBOOT 12 DEXP_B : ℝ) ≤ 1 := by
        rw [div_add_div _ _ (ne_of_gt hePR) (ne_of_gt heKR), div_le_one (mul_pos hePR heKR)]
        linarith
      exact Or.inl (by linarith)
  refine ⟨⟨div_pos (by exact_mod_cast hu0) hDR, div_lt_div_of_pos_right (by exact_mod_cast hu01) hDR,
    (div_le_iff₀ hDR).mpr (by exact_mod_cast hu10), div_pos (by exact_mod_cast hs) hDR,
    hJR0, div_pos (by exact_mod_cast hP) hDR, div_pos (by exact_mod_cast hK) hDR,
    hyR0, hyR1, hzR0, hzR1, hpR0, hpR1, hf1_eq, hp_lt_exp⟩, ho1aR, hbUbR, hend, hpkR⟩


public lemma checkBootChunk_append {sites : List (ℤ × ℤ)}
    {u0 f0 s0 u1 f1 s1 u2 f2 s2 : ℤ} {xs ys : List BootRow}
    (hx : checkBootChunk sites u0 f0 s0 xs = some (u1, f1, s1))
    (hy : checkBootChunk sites u1 f1 s1 ys = some (u2, f2, s2)) :
    checkBootChunk sites u0 f0 s0 (xs ++ ys) = some (u2, f2, s2) := by
  induction xs generalizing u0 f0 s0 with
  | nil =>
    simp only [checkBootChunk, Option.some.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl, rfl⟩
    exact hy
  | cons r rest ih =>
    simp only [List.cons_append, checkBootChunk] at hx ⊢
    by_cases hcond : ((r.uPrevN == u0) && (r.fPrevN == f0) && (r.sN ≤ s0) && checkBootRow sites r) = true
    · simp only [hcond, ↓reduceIte] at hx ⊢; exact ih hx
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hx; cases hx

private lemma evalBootRows_go_props {sites : List (ℤ × ℤ)} (A0N S0N : ℤ) :
    ∀ (rows : List BootRow) (u0 f0 s0 uEnd fEnd sEnd : ℤ),
      checkBootChunk sites u0 f0 s0 rows = some (uEnd, fEnd, sEnd) →
      (∀ r ∈ rows, checkBootRow sites r = true) ∧
      (∀ t : ℝ, (u0 : ℝ) / DBOOT < t → t ≤ (uEnd : ℝ) / DBOOT →
        ∃ r ∈ rows,
          (r.uPrevN : ℝ) / DBOOT ≤ t ∧ t ≤ (r.uN : ℝ) / DBOOT ∧
          evalBootRowsGo A0N S0N t rows = (r.fPrevN : ℝ) / DFBOOT + ((r.sN : ℝ) / DBOOT) * (t - (r.uPrevN : ℝ) / DBOOT) ∧
          (r.sN : ℝ) ≤ (s0 : ℝ) ∧
          (∀ t' : ℝ, (u0 : ℝ) / DBOOT < t' → t' ≤ t →
            evalBootRowsGo A0N S0N t' rows ≤ evalBootRowsGo A0N S0N t rows - ((r.sN : ℝ) / DBOOT) * (t - t')) ∧
          (f0 : ℝ) / DFBOOT ≤ evalBootRowsGo A0N S0N t rows - ((r.sN : ℝ) / DBOOT) * (t - (u0 : ℝ) / DBOOT)) ∧
      (∀ P K : ℝ,
        (f0 : ℝ) / DFBOOT ≤ P + K * ((u0 : ℝ) / DBOOT) →
        (∀ r ∈ rows, (r.fCurN : ℝ) / DFBOOT ≤ P + K * ((r.uN : ℝ) / DBOOT)) →
        ∀ t : ℝ, (u0 : ℝ) / DBOOT < t → t ≤ (uEnd : ℝ) / DBOOT →
          evalBootRowsGo A0N S0N t rows ≤ P + K * t) := by
  intro rows
  induction rows with
  | nil =>
    intro u0 f0 s0 uEnd fEnd sEnd hchk
    simp only [checkBootChunk, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl, rfl⟩
    refine ⟨(fun _ h => by cases h), (fun t h1 h2 => by linarith only [h1, h2]), (fun _ _ _ _ t h1 h2 => by linarith only [h1, h2])⟩
  | cons r rest ih =>
    intro u0 f0 s0 uEnd fEnd sEnd hchk
    simp only [checkBootChunk] at hchk
    by_cases hcond : ((r.uPrevN == u0) && (r.fPrevN == f0) && (r.sN ≤ s0) && checkBootRow sites r) = true
    · simp only [hcond, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨huPrev, hfPrev⟩, hsLe⟩, hrow⟩
      obtain ⟨hrest_ok, hrest_cell, hrest_le⟩ := ih r.uN r.fCurN r.sN uEnd fEnd sEnd hchk
      have hr_snd := checkBootRow_sound hrow
      have hDR : (0 : ℝ) < DBOOT := by unfold DBOOT; norm_num
      have hfCur_eq : (r.fCurN : ℝ) / DFBOOT =
          (r.fPrevN : ℝ) / DFBOOT + ((r.sN : ℝ) / DBOOT) * ((r.uN : ℝ) / DBOOT - (r.uPrevN : ℝ) / DBOOT) :=
        hr_snd.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      refine ⟨?_, ?_, ?_⟩
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hmem
        · exact hrow
        · exact hrest_ok r' hmem
      · intro t htlo hthi
        by_cases hle : t ≤ (r.uN : ℝ) / DBOOT
        · refine ⟨r, List.mem_cons_self, ?_, hle, ?_, by exact_mod_cast hsLe, ?_, ?_⟩
          · rw [huPrev]; exact le_of_lt htlo
          · simp only [evalBootRowsGo, hle, ↓reduceIte]
          · intro t' ht'lo ht'le
            have ht'u : t' ≤ (r.uN : ℝ) / DBOOT := le_trans ht'le hle
            simp only [evalBootRowsGo, hle, ht'u, ↓reduceIte]; ring_nf; exact le_rfl
          · simp only [evalBootRowsGo, hle, ↓reduceIte]; rw [huPrev, hfPrev]; ring_nf; exact le_rfl
        · push Not at hle
          obtain ⟨r', hr'mem, hr'lo, hr'hi, hr'eq, hr's, hr'conc, hr'u0⟩ := hrest_cell t hle hthi
          have hs_chain : (r'.sN : ℝ) ≤ (s0 : ℝ) := le_trans hr's (by exact_mod_cast hsLe)
          refine ⟨r', List.mem_cons_of_mem r hr'mem, hr'lo, hr'hi, ?_, hs_chain, ?_, ?_⟩
          · simp only [evalBootRowsGo, not_le.mpr hle, ↓reduceIte]; exact hr'eq
          · intro t' ht'lo ht'le
            simp only [evalBootRowsGo, not_le.mpr hle, ↓reduceIte]
            by_cases ht'u : t' ≤ (r.uN : ℝ) / DBOOT
            · simp only [ht'u, ↓reduceIte]
              have hs_ge : (r'.sN : ℝ) / DBOOT ≤ (r.sN : ℝ) / DBOOT :=
                div_le_div_of_nonneg_right hr's (le_of_lt hDR)
              have hdiff_nn : 0 ≤ (r.uN : ℝ) / DBOOT - t' := sub_nonneg.mpr ht'u
              have hcell_drop : (r.fPrevN : ℝ) / DFBOOT + ((r.sN : ℝ) / DBOOT) * (t' - (r.uPrevN : ℝ) / DBOOT) ≤
                  (r.fCurN : ℝ) / DFBOOT - ((r'.sN : ℝ) / DBOOT) * ((r.uN : ℝ) / DBOOT - t') := by
                rw [hfCur_eq]
                have h1 : ((r'.sN : ℝ) / DBOOT) * ((r.uN : ℝ) / DBOOT - t') ≤
                    ((r.sN : ℝ) / DBOOT) * ((r.uN : ℝ) / DBOOT - t') :=
                  mul_le_mul_of_nonneg_right hs_ge hdiff_nn
                linarith
              linarith
            · push Not at ht'u
              simp only [not_le.mpr ht'u, ↓reduceIte]
              exact hr'conc t' ht'u ht'le
          · simp only [evalBootRowsGo, not_le.mpr hle, ↓reduceIte]
            have hs_ge : (r'.sN : ℝ) / DBOOT ≤ (r.sN : ℝ) / DBOOT :=
              div_le_div_of_nonneg_right hr's (le_of_lt hDR)
            have hdu_nn : 0 ≤ (r.uN : ℝ) / DBOOT - (u0 : ℝ) / DBOOT := by
              rw [← huPrev]; exact le_of_lt (sub_pos.mpr hr_snd.1.2.1)
            have hstep : (f0 : ℝ) / DFBOOT ≤
                (r.fCurN : ℝ) / DFBOOT - ((r'.sN : ℝ) / DBOOT) * ((r.uN : ℝ) / DBOOT - (u0 : ℝ) / DBOOT) := by
              rw [hfCur_eq, huPrev, hfPrev]
              have h1 := mul_le_mul_of_nonneg_right hs_ge hdu_nn
              linarith
            linarith
      · intro P K hbase hknots t htlo hthi
        by_cases hle : t ≤ (r.uN : ℝ) / DBOOT
        · simp only [evalBootRowsGo, hle, ↓reduceIte]
          set u0R : ℝ := (r.uPrevN : ℝ) / DBOOT
          set u1R : ℝ := (r.uN : ℝ) / DBOOT
          have hdu : 0 < u1R - u0R := sub_pos.mpr hr_snd.1.2.1
          set lam : ℝ := (t - u0R) / (u1R - u0R)
          have hlam0 : 0 ≤ lam := div_nonneg (by dsimp [u0R]; rw [huPrev]; linarith only [htlo]) (le_of_lt hdu)
          have hlam1 : lam ≤ 1 := (div_le_one hdu).mpr (by dsimp [u1R]; linarith only [hle])
          have ht_eq : t = (1 - lam) * u0R + lam * u1R := by
            dsimp [lam]; field_simp [ne_of_gt hdu]; ring
          have hf_eq : (r.fPrevN : ℝ) / DFBOOT + ((r.sN : ℝ) / DBOOT) * (t - u0R) =
              (1 - lam) * ((r.fPrevN : ℝ) / DFBOOT) + lam * ((r.fCurN : ℝ) / DFBOOT) := by
            rw [hfCur_eq]; dsimp [lam]; field_simp [ne_of_gt hdu]; ring
          have h0 : (r.fPrevN : ℝ) / DFBOOT ≤ P + K * u0R := by dsimp [u0R]; rw [huPrev, hfPrev]; exact hbase
          have h1 : (r.fCurN : ℝ) / DFBOOT ≤ P + K * u1R := hknots r List.mem_cons_self
          rw [hf_eq, ht_eq]; nlinarith only [hlam0, hlam1, h0, h1]
        · push Not at hle
          simp only [evalBootRowsGo, not_le.mpr hle, ↓reduceIte]
          exact hrest_le P K (hknots r List.mem_cons_self)
            (fun r' hr' => hknots r' (List.mem_cons_of_mem r hr')) t hle hthi
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk; cases hchk

private lemma boot_exists_uniform_C {sites : List (ℤ × ℤ)} (rows : List BootRow)
    (hok : ∀ r ∈ rows, checkBootRow sites r = true) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r ∈ rows,
      let s : ℝ := (r.sN : ℝ) / DBOOT
      let J : ℝ := (r.JN : ℝ) / DBOOT
      let P : ℝ := (r.PN : ℝ) / DBOOT
      let _y : ℝ := (r.yN : ℝ) / DBOOT
      let _z : ℝ := (r.zN : ℝ) / DBOOT
      let p : ℝ := (r.pN : ℝ) / DBOOT
      let bUb : ℝ := (r.bUbN : ℝ) / DBOOT
      let d : ℝ := ((1 - Real.exp (-s)) - p) / 2
      Real.log (1 / d) ≤ C ∧
      ∀ (b1 b2 : ℝ), Real.exp (-b1) + Real.exp (-b2) ≤ Real.exp (-bUb) →
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (X Y : Finset α), X.Nonempty → Y.Nonempty →
          (1 / 2 : ℝ) * (X.card : ℝ) ≤ ((X.filter fun i => (p + d) * (Y.card : ℝ) ≤ ((colorNbhd c Y 0 i).card : ℝ)).card : ℝ) →
          ∃ h0 h1 h2 : ℕ, ∃ X' Y' : Finset α,
            OneWalk c X Y h0 h1 h2 X' Y' ∧
            Real.log X.card + J * Real.log Y.card ≤
              J * P * h0 + b1 * h1 + b2 * h2 + J * Real.log Y'.card + C := by
  induction rows with
  | nil => exact ⟨1, le_rfl, fun _ h => by cases h⟩
  | cons r rest ih =>
    obtain ⟨C_rest, hC_rest1, hrest⟩ := ih (fun r' hr' => hok r' (List.mem_cons_of_mem r hr'))
    have hr := checkBootRow_sound (hok r List.mem_cons_self)
    rcases hr with ⟨⟨_, _, _, hs0, hJ0, _, _, hy0, hy1, hz0, hz1, hp0, hp1, _, hp_exp⟩, ho1a, hbUb, _, _⟩
    set d : ℝ := ((1 - Real.exp (-((r.sN : ℝ) / DBOOT))) - (r.pN : ℝ) / DBOOT) / 2
    have hd0 : 0 < d := by dsimp [d]; linarith
    have ho1b : Real.exp (-((r.bUbN : ℝ) / DBOOT)) <
        Real.exp (-(-Real.log ((r.yN : ℝ) / DBOOT) - (1 - (r.zN : ℝ) / DBOOT) * (1 - (r.yN : ℝ) / DBOOT) +
          ((r.JN : ℝ) / DBOOT) * divK ((r.pN : ℝ) / DBOOT) ((r.zN : ℝ) / DBOOT))) :=
      Real.exp_lt_exp.mpr (by linarith)
    obtain ⟨C1, hC1pos, hwalk⟩ := one_walk_bound_uniform hp0 hp1 hy0 hy1 hz0 hz1 hJ0
      (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2) hd0 ho1a ho1b
    refine ⟨max C_rest (max C1 (Real.log (1 / d))), le_trans hC_rest1 (le_max_left _ _), fun r' hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hmem
    · refine ⟨le_trans (le_max_right _ _) (le_max_right _ _), fun b1 b2 hμ α _ c hsym X Y hX hY hdeg => ?_⟩
      obtain ⟨h0, h1, h2, X', Y', hw, hbd⟩ := hwalk b1 b2 hμ c hsym X Y hX hY hdeg
      exact ⟨h0, h1, h2, X', Y', hw, le_trans hbd (by linarith [le_max_left C1 (Real.log (1 / d)), le_max_right C_rest (max C1 (Real.log (1 / d)))])⟩
    · obtain ⟨hlog_r, hwalk_r⟩ := hrest r' hmem
      refine ⟨le_trans hlog_r (le_max_left _ _), fun b1 b2 hμ α _ c hsym X Y hX hY hdeg => ?_⟩
      obtain ⟨h0, h1, h2, X', Y', hw, hbd⟩ := hwalk_r b1 b2 hμ c hsym X Y hX hY hdeg
      exact ⟨h0, h1, h2, X', Y', hw, le_trans hbd (by linarith [le_max_left C_rest (max C1 (Real.log (1 / d)))])⟩

public theorem boot_profile_sound {A0N S0N u0N f0N fEnd sEnd : ℤ} {rows : List BootRow}
    (hinit : checkBootInit A0N S0N u0N f0N = true)
    (hcov : checkBootChunk (sitesFromRows A0N u0N f0N rows) u0N f0N S0N rows = some (10 * DBOOT, fEnd, sEnd)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (W : Finset α) (k : Fin 3 → ℕ), W.Nonempty → Avoids c W k →
          ∀ (l1 l2 : ℝ), 0 < l1 → 0 < l2 → l1 + l2 = 1 →
            ((k 1 : ℝ) + (k 2 : ℝ)) ≤ 10 * (k 0 : ℝ) →
            Real.log W.card ≤
              (k 0 : ℝ) * evalBootRows A0N S0N u0N rows (((k 1 : ℝ) + (k 2 : ℝ)) / (k 0 : ℝ)) +
              (k 1 : ℝ) * Real.log (1 / l1) + (k 2 : ℝ) * Real.log (1 / l2) + C := by
  obtain ⟨hA0, hS0, hu0_eq, hf0_eq, hinit_ent⟩ := checkBootInit_sound hinit
  obtain ⟨hrows_ok, hcells, hle_line⟩ := evalBootRows_go_props A0N S0N rows u0N f0N S0N (10 * DBOOT) fEnd sEnd hcov
  obtain ⟨C, hC1, hC_rows⟩ := boot_exists_uniform_C rows hrows_ok
  have hDR : (0 : ℝ) < DBOOT := by unfold DBOOT; norm_num
  have h10_eq : ((10 * DBOOT : ℤ) : ℝ) / DBOOT = 10 := by push_cast; field_simp [ne_of_gt hDR]
  have hF_nonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 10 → 0 ≤ evalBootRows A0N S0N u0N rows t := by
    intro t ht0 ht10
    unfold evalBootRows
    by_cases hbase : t ≤ (u0N : ℝ) / DBOOT
    · simp only [hbase, ↓reduceIte]; nlinarith
    · push Not at hbase
      simp only [not_le.mpr hbase, ↓reduceIte]
      obtain ⟨r, hrmem, _, _, hreq, _, _, hru0⟩ := hcells t hbase (by rwa [h10_eq])
      have hr := checkBootRow_sound (hrows_ok r hrmem)
      have hs0 : 0 < (r.sN : ℝ) / DBOOT := hr.1.2.2.2.1
      have hf0_pos : 0 < (f0N : ℝ) / DFBOOT := by
        rw [hf0_eq]; have : 0 < (u0N : ℝ) / DBOOT := by rw [hu0_eq]; unfold DBOOT; norm_num
        nlinarith
      have hsub : 0 ≤ t - (u0N : ℝ) / DBOOT := by linarith
      nlinarith
  have hF_le_sites : ∀ (P K : ℝ),
      (∀ q ∈ sitesFromRows A0N u0N f0N rows, (q.2 : ℝ) / DFBOOT ≤ P + K * ((q.1 : ℝ) / DBOOT)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 10 → evalBootRows A0N S0N u0N rows t ≤ P + K * t := by
    intro P K hdom t ht0 ht10
    have h0 : (A0N : ℝ) / DBOOT ≤ P + K * 0 := by
      have hm := hdom (0, A0N * 10000) (by simp [sitesFromRows])
      have hsc : ((A0N * 10000 : ℤ) : ℝ) / DFBOOT = (A0N : ℝ) / DBOOT := by
        unfold DFBOOT DBOOT; push_cast; ring
      rw [hsc] at hm; simp only [Int.cast_zero, zero_div, mul_zero, add_zero] at hm ⊢; exact hm
    have hu0_dom : (f0N : ℝ) / DFBOOT ≤ P + K * ((u0N : ℝ) / DBOOT) :=
      hdom (u0N, f0N) (by simp [sitesFromRows])
    unfold evalBootRows
    by_cases hbase : t ≤ (u0N : ℝ) / DBOOT
    · simp only [hbase, ↓reduceIte]
      have hu0p : 0 < (u0N : ℝ) / DBOOT := by rw [hu0_eq]; unfold DBOOT; norm_num
      set lam : ℝ := t / ((u0N : ℝ) / DBOOT)
      have hlam0 : 0 ≤ lam := div_nonneg ht0 (le_of_lt hu0p)
      have hlam1 : lam ≤ 1 := (div_le_one hu0p).mpr hbase
      have ht_eq : t = lam * ((u0N : ℝ) / DBOOT) := by dsimp [lam]; field_simp [ne_of_gt hu0p]
      have hf_eq : (A0N : ℝ) / DBOOT + ((S0N : ℝ) / DBOOT) * t =
          (1 - lam) * ((A0N : ℝ) / DBOOT) + lam * ((f0N : ℝ) / DFBOOT) := by
        rw [hf0_eq, ht_eq]; ring
      rw [hf_eq, ht_eq]; nlinarith
    · push Not at hbase
      simp only [not_le.mpr hbase, ↓reduceIte]
      exact hle_line P K hu0_dom
        (fun r hr => hdom (r.uN, r.fCurN) (by simp only [sitesFromRows, List.mem_cons, List.mem_map]; exact Or.inr (Or.inr ⟨r, hr, rfl⟩)))
        t hbase (by rwa [h10_eq])
  refine ⟨C, by linarith, fun {α} _ c hsym => ?_⟩
  suffices hind : ∀ (s : ℕ) (W : Finset α) (k : Fin 3 → ℕ),
      k 0 + k 1 + k 2 = s → W.Nonempty → Avoids c W k →
      ∀ (l1 l2 : ℝ), 0 < l1 → 0 < l2 → l1 + l2 = 1 →
        ((k 1 : ℝ) + (k 2 : ℝ)) ≤ 10 * (k 0 : ℝ) →
        Real.log W.card ≤
          (k 0 : ℝ) * evalBootRows A0N S0N u0N rows (((k 1 : ℝ) + (k 2 : ℝ)) / (k 0 : ℝ)) +
          (k 1 : ℝ) * Real.log (1 / l1) + (k 2 : ℝ) * Real.log (1 / l2) + C by
    intro W k hW hA l1 l2 hl1 hl2 hlsum ht10
    exact hind (k 0 + k 1 + k 2) W k rfl hW hA l1 l2 hl1 hl2 hlsum ht10
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro W k hs hW hA l1 l2 hl1 hl2 hlsum ht10
    have hk0_2 : 2 ≤ k 0 := avoids_ge_two hA hW 0
    have hk1_2 : 2 ≤ k 1 := avoids_ge_two hA hW 1
    have hk2_2 : 2 ≤ k 2 := avoids_ge_two hA hW 2
    have hk0_pos : (0 : ℝ) < k 0 := by exact_mod_cast (by omega : 0 < k 0)
    set t : ℝ := ((k 1 : ℝ) + (k 2 : ℝ)) / (k 0 : ℝ)
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht_le10 : t ≤ 10 := (div_le_iff₀ hk0_pos).mpr ht10
    have hl1_le1 : l1 ≤ 1 := by linarith
    have hl2_le1 : l2 ≤ 1 := by linarith
    have hlog_l1_nn : 0 ≤ Real.log (1 / l1) := Real.log_nonneg ((one_le_div hl1).mpr hl1_le1)
    have hlog_l2_nn : 0 ≤ Real.log (1 / l2) := Real.log_nonneg ((one_le_div hl2).mpr hl2_le1)
    by_cases hbase : t ≤ (u0N : ℝ) / DBOOT
    ·
      have helem := elem_entropy_h1 hsym hW hA hl1 hl2 (le_of_eq hlsum) hinit_ent
      have hFbase : evalBootRows A0N S0N u0N rows t = (A0N : ℝ) / DBOOT + ((S0N : ℝ) / DBOOT) * t := by
        unfold evalBootRows; simp only [hbase, ↓reduceIte]
      rw [hFbase]
      have hmul : (k 0 : ℝ) * ((A0N : ℝ) / DBOOT + ((S0N : ℝ) / DBOOT) * t) =
          ((A0N : ℝ) / DBOOT) * (k 0 : ℝ) + ((S0N : ℝ) / DBOOT) * ((k 1 : ℝ) + (k 2 : ℝ)) := by
        dsimp [t]; field_simp [ne_of_gt hk0_pos]
      linarith
    ·
      push Not at hbase
      obtain ⟨r, hrmem, hrlo, hrhi, hreq, hrs0, hrconc, hru0⟩ := hcells t hbase (by rwa [h10_eq])
      have hFt : evalBootRows A0N S0N u0N rows t =
          (r.fPrevN : ℝ) / DFBOOT + ((r.sN : ℝ) / DBOOT) * (t - (r.uPrevN : ℝ) / DBOOT) := by
        unfold evalBootRows; simp only [not_le.mpr hbase, ↓reduceIte]; exact hreq
      have hr_snd := checkBootRow_sound (hrows_ok r hrmem)
      rcases hr_snd with ⟨⟨_, _, _, hs0, hJ0, hP0, hK0, hy0, hy1, hz0, hz1, hp0, hp1, _, hp_exp⟩,
        ho1a, hbUb, hcell_ineq, hpk⟩
      set s_r : ℝ := (r.sN : ℝ) / DBOOT
      set J : ℝ := (r.JN : ℝ) / DBOOT
      set P : ℝ := (r.PN : ℝ) / DBOOT
      set K : ℝ := (r.KN : ℝ) / DBOOT
      set p : ℝ := (r.pN : ℝ) / DBOOT
      set bUb : ℝ := (r.bUbN : ℝ) / DBOOT
      set d : ℝ := ((1 - Real.exp (-s_r)) - p) / 2
      have hd0 : 0 < d := by dsimp [d]; linarith
      obtain ⟨hlogd_le, hwalk_r⟩ := hC_rows r hrmem
      by_cases hsmall : (W.card : ℝ) < 1 / d
      · have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
        have hlogW : Real.log W.card ≤ C := le_trans (le_of_lt (Real.log_lt_log hWpos hsmall)) hlogd_le
        have hFnn := hF_nonneg t ht0 ht_le10
        have hk1nn : (0 : ℝ) ≤ (k 1 : ℝ) := Nat.cast_nonneg _
        have hk2nn : (0 : ℝ) ≤ (k 2 : ℝ) := Nat.cast_nonneg _
        nlinarith only [hlogW, hFnn, hk0_pos, hlog_l1_nn, hlog_l2_nn, hk1nn, hk2nn]
      · push Not at hsmall
        by_cases hdense : (1 / 2 : ℝ) * (W.card : ℝ) ≤
            ((W.filter fun i => (p + d) * (W.card : ℝ) ≤ ((colorNbhd c W 0 i).card : ℝ)).card : ℝ)
        ·
          set b1 : ℝ := bUb + Real.log (1 / l1)
          set b2 : ℝ := bUb + Real.log (1 / l2)
          have hμ_eq : Real.exp (-b1) + Real.exp (-b2) ≤ Real.exp (-bUb) := by
            have he1 : Real.exp (-b1) = l1 * Real.exp (-bUb) := by
              dsimp [b1]; rw [neg_add, Real.exp_add, one_div, Real.log_inv, neg_neg, Real.exp_log hl1]; ring
            have he2 : Real.exp (-b2) = l2 * Real.exp (-bUb) := by
              dsimp [b2]; rw [neg_add, Real.exp_add, one_div, Real.log_inv, neg_neg, Real.exp_log hl2]; ring
            rw [he1, he2, ← add_mul, hlsum, one_mul]
          obtain ⟨h0, h1, h2, X', Y', hw, hbd⟩ := hwalk_r b1 b2 hμ_eq c hsym W W hW hW hdense
          obtain ⟨_, _, hY'ne, hY'sub, hh0_le, hh1_le, hh2_le, hAY'⟩ := hw.avoids_terminal hsym (Finset.Subset.refl W) hA
          have hcell_t := hcell_ineq t hrlo hrhi
          have hcell_k : J * (P * (k 0 : ℝ) + K * ((k 1 : ℝ) + (k 2 : ℝ))) + bUb * ((k 1 : ℝ) + (k 2 : ℝ)) <
              (1 + J) * ((k 0 : ℝ) * evalBootRows A0N S0N u0N rows t) := by
            rw [hFt]
            have hm := mul_lt_mul_of_pos_left hcell_t hk0_pos
            have hl : (k 0 : ℝ) * (J * (P + K * t) + bUb * t) =
                J * (P * (k 0 : ℝ) + K * ((k 1 : ℝ) + (k 2 : ℝ))) + bUb * ((k 1 : ℝ) + (k 2 : ℝ)) := by
              dsimp [t]; field_simp [ne_of_gt hk0_pos]
            linarith
          have hb12_ub : b1 * (h1 : ℝ) + b2 * (h2 : ℝ) ≤
              bUb * ((k 1 : ℝ) + (k 2 : ℝ)) + (k 1 : ℝ) * Real.log (1 / l1) + (k 2 : ℝ) * Real.log (1 / l2) := by
            have hh1R : (h1 : ℝ) ≤ (k 1 : ℝ) := by exact_mod_cast (by omega : h1 ≤ k 1)
            have hh2R : (h2 : ℝ) ≤ (k 2 : ℝ) := by exact_mod_cast (by omega : h2 ≤ k 2)
            have hbUb_pos : 0 < bUb := by
              have hly : Real.log ((r.yN : ℝ) / DBOOT) ≤ (r.yN : ℝ) / DBOOT - 1 := Real.log_le_sub_one_of_pos hy0
              have hz_ge : -p ≤ (1 - p) * ((r.zN : ℝ) / DBOOT) :=
                le_trans (neg_nonpos.mpr (le_of_lt hp0)) (mul_nonneg (le_of_lt (sub_pos.mpr hp1)) (le_of_lt hz0))
              have hdk := divK_nonneg hp0 (le_of_lt hp1) hz_ge (le_of_lt hz1)
              have h1zy : (1 - (r.zN : ℝ) / DBOOT) * (1 - (r.yN : ℝ) / DBOOT) ≤ 1 - (r.yN : ℝ) / DBOOT :=
                mul_le_of_le_one_left (le_of_lt (sub_pos.mpr hy1)) (by linarith only [hz0])
              have hJdk : 0 ≤ J * divK p ((r.zN : ℝ) / DBOOT) := mul_nonneg (le_of_lt hJ0) hdk
              linarith only [hly, h1zy, hJdk, hbUb]
            have h1 := mul_le_mul_of_nonneg_left hh1R (add_nonneg (le_of_lt hbUb_pos) hlog_l1_nn)
            have h2 := mul_le_mul_of_nonneg_left hh2R (add_nonneg (le_of_lt hbUb_pos) hlog_l2_nn)
            dsimp [b1, b2]; linarith only [h1, h2]
          rcases hpk with hPK_elem | ⟨hK10, hPK10, hdom_sites⟩
          ·
            have hY'log := elem_entropy_h1 hsym hY'ne hAY' hl1 hl2 (le_of_eq hlsum) hPK_elem
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.cast_sub (by omega : h0 ≤ k 0)] at hY'log
            have hJY' := mul_le_mul_of_nonneg_left (le_of_lt hY'log) (le_of_lt hJ0)
            have hstep : (1 + J) * Real.log W.card ≤
                (1 + J) * ((k 0 : ℝ) * evalBootRows A0N S0N u0N rows t +
                  (k 1 : ℝ) * Real.log (1 / l1) + (k 2 : ℝ) * Real.log (1 / l2)) + C := by
              linarith only [hbd, hcell_k, hb12_ub, hJY']
            nlinarith only [hstep, hJ0, hC1]
          ·
            by_cases hh0_zero : h0 = 0
            ·
              have hY'leW : Real.log Y'.card ≤ Real.log W.card :=
                Real.log_le_log (by exact_mod_cast hY'ne.card_pos) (by exact_mod_cast Finset.card_le_card hY'sub)
              have hF_le_PK : evalBootRows A0N S0N u0N rows t ≤ P + K * t :=
                hF_le_sites P K hdom_sites t ht0 ht_le10
              have hF_le_PK_k : (k 0 : ℝ) * evalBootRows A0N S0N u0N rows t ≤
                  P * (k 0 : ℝ) + K * ((k 1 : ℝ) + (k 2 : ℝ)) := by
                have hm := mul_le_mul_of_nonneg_left hF_le_PK (le_of_lt hk0_pos)
                have hrw : (k 0 : ℝ) * (P + K * t) = P * (k 0 : ℝ) + K * ((k 1 : ℝ) + (k 2 : ℝ)) := by
                  dsimp [t]; field_simp [ne_of_gt hk0_pos]
                linarith only [hm, hrw]
              rw [hh0_zero, Nat.cast_zero, mul_zero, zero_add] at hbd
              have hJY' := mul_le_mul_of_nonneg_left hY'leW (le_of_lt hJ0)
              have hJF := mul_le_mul_of_nonneg_left hF_le_PK_k (le_of_lt hJ0)
              linarith only [hbd, hcell_k, hb12_ub, hJY', hJF]
            ·
              have hY'bd : Real.log Y'.card ≤
                  P * ((k 0 - h0 : ℕ) : ℝ) + K * ((k 1 : ℝ) + (k 2 : ℝ)) +
                  (k 1 : ℝ) * Real.log (1 / l1) + (k 2 : ℝ) * Real.log (1 / l2) + C := by
                by_cases htail : 10 * ((k 0 - h0 : ℕ) : ℝ) ≤ (k 1 : ℝ) + (k 2 : ℝ)
                · have ht10' := elem_entropy_tail10 hsym hY'ne hAY' hl1 hl2 (le_of_eq hlsum)
                    (by simpa using htail) hK10 hPK10
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at ht10'
                  linarith only [ht10', hC1]
                · push Not at htail
                  have hlt_s : (k 0 - h0) + k 1 + k 2 < s := by omega
                  have hih := ih ((k 0 - h0) + k 1 + k 2) hlt_s Y' ![k 0 - h0, k 1, k 2]
                    (by simp) hY'ne hAY' l1 l2 hl1 hl2 hlsum (by simpa using le_of_lt htail)
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hih
                  have hk0'_pos : (0 : ℝ) < ((k 0 - h0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k 0 - h0)
                  have ht'_le : ((k 1 : ℝ) + (k 2 : ℝ)) / ((k 0 - h0 : ℕ) : ℝ) ≤ 10 :=
                    (div_le_iff₀ hk0'_pos).mpr (le_of_lt htail)
                  have hdom_t' := hF_le_sites P K hdom_sites _ (by positivity) ht'_le
                  have hmul_t' : ((k 0 - h0 : ℕ) : ℝ) * evalBootRows A0N S0N u0N rows (((k 1 : ℝ) + (k 2 : ℝ)) / ((k 0 - h0 : ℕ) : ℝ)) ≤
                      P * ((k 0 - h0 : ℕ) : ℝ) + K * ((k 1 : ℝ) + (k 2 : ℝ)) := by
                    have hm := mul_le_mul_of_nonneg_left hdom_t' (le_of_lt hk0'_pos)
                    have hrw : ((k 0 - h0 : ℕ) : ℝ) * (P + K * (((k 1 : ℝ) + (k 2 : ℝ)) / ((k 0 - h0 : ℕ) : ℝ))) =
                        P * ((k 0 - h0 : ℕ) : ℝ) + K * ((k 1 : ℝ) + (k 2 : ℝ)) := by
                      field_simp [ne_of_gt hk0'_pos]
                    linarith only [hm, hrw]
                  linarith only [hih, hmul_t']
              have hsub_cast : ((k 0 - h0 : ℕ) : ℝ) = (k 0 : ℝ) - (h0 : ℝ) := Nat.cast_sub (by omega)
              rw [hsub_cast] at hY'bd
              have hJY' := mul_le_mul_of_nonneg_left hY'bd (le_of_lt hJ0)
              have hstep : (1 + J) * Real.log W.card ≤
                  (1 + J) * ((k 0 : ℝ) * evalBootRows A0N S0N u0N rows t +
                    (k 1 : ℝ) * Real.log (1 / l1) + (k 2 : ℝ) * Real.log (1 / l2) + C) := by
                linarith only [hbd, hcell_k, hb12_ub, hJY']
              nlinarith only [hstep, hJ0]
        ·
          push Not at hdense
          have hex_v : ∃ v ∈ W, ((colorNbhd c W 0 v).card : ℝ) < (p + d) * (W.card : ℝ) := by
            by_contra hall; push Not at hall
            have hfilt : W.filter (fun i => (p + d) * (W.card : ℝ) ≤ ((colorNbhd c W 0 i).card : ℝ)) = W :=
              Finset.filter_true_of_mem fun i hi => hall i hi
            rw [hfilt] at hdense
            have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
            linarith only [hdense, hWpos]
          obtain ⟨v, hvW, hdeg0⟩ := hex_v
          have hsum_deg := sum_card_colorNbhd c W hvW
          rw [Fin.sum_univ_three] at hsum_deg
          have h12_sum : Real.exp (-s_r) * (W.card : ℝ) <
              ((colorNbhd c W 1 v).card : ℝ) + ((colorNbhd c W 2 v).card : ℝ) := by
            have hsumR : ((colorNbhd c W 0 v).card : ℝ) + ((colorNbhd c W 1 v).card : ℝ) +
                ((colorNbhd c W 2 v).card : ℝ) + 1 = (W.card : ℝ) := by
              have hN : (colorNbhd c W 0 v).card + (colorNbhd c W 1 v).card + (colorNbhd c W 2 v).card + 1 = W.card := by
                have := hW.card_pos; omega
              exact_mod_cast hN
            have hd_gap : (1 - p - d) * (W.card : ℝ) = Real.exp (-s_r) * (W.card : ℝ) + d * (W.card : ℝ) := by dsimp [d]; ring
            have hdW : 1 ≤ d * (W.card : ℝ) := (div_le_iff₀' hd0).mp hsmall
            linarith only [hsumR, hdeg0, hd_gap, hdW]
          have hchoice : l1 * Real.exp (-s_r) * (W.card : ℝ) ≤ ((colorNbhd c W 1 v).card : ℝ) ∨
              l2 * Real.exp (-s_r) * (W.card : ℝ) ≤ ((colorNbhd c W 2 v).card : ℝ) := by
            by_contra hboth; push Not at hboth
            have hadd : l1 * Real.exp (-s_r) * (W.card : ℝ) + l2 * Real.exp (-s_r) * (W.card : ℝ) =
                Real.exp (-s_r) * (W.card : ℝ) := by
              rw [← add_mul, ← add_mul, hlsum, one_mul]
            linarith only [hboth.1, hboth.2, hadd, h12_sum]
          set t' : ℝ := ((k 1 : ℝ) + (k 2 : ℝ) - 1) / (k 0 : ℝ)
          have ht'_le_t : t' ≤ t := by
            dsimp [t', t]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hk0_pos)
          have ht'_nn : 0 ≤ t' := by
            dsimp [t']; apply div_nonneg _ (le_of_lt hk0_pos)
            have h1 : (2 : ℝ) ≤ k 1 := by exact_mod_cast hk1_2
            have h2 : (2 : ℝ) ≤ k 2 := by exact_mod_cast hk2_2
            linarith only [h1, h2]
          have hF_drop : evalBootRows A0N S0N u0N rows t' ≤ evalBootRows A0N S0N u0N rows t - s_r * (t - t') := by
            by_cases ht'base : t' ≤ (u0N : ℝ) / DBOOT
            · have hFt' : evalBootRows A0N S0N u0N rows t' = (A0N : ℝ) / DBOOT + ((S0N : ℝ) / DBOOT) * t' := by
                unfold evalBootRows; simp only [ht'base, ↓reduceIte]
              have hFt_go : evalBootRows A0N S0N u0N rows t = evalBootRowsGo A0N S0N t rows := by
                unfold evalBootRows; simp only [not_le.mpr hbase, ↓reduceIte]
              rw [hFt', hFt_go]
              have hs_le_S0 : s_r ≤ (S0N : ℝ) / DBOOT := div_le_div_of_nonneg_right hrs0 (le_of_lt hDR)
              have hdu_nn : 0 ≤ (u0N : ℝ) / DBOOT - t' := sub_nonneg.mpr ht'base
              have hbase_drop : (A0N : ℝ) / DBOOT + ((S0N : ℝ) / DBOOT) * t' ≤
                  (f0N : ℝ) / DFBOOT - s_r * ((u0N : ℝ) / DBOOT - t') := by
                rw [hf0_eq]
                have h1 := mul_le_mul_of_nonneg_right hs_le_S0 hdu_nn
                linarith only [h1]
              have hr_alg : s_r * ((u0N : ℝ) / DBOOT - t') + s_r * (t - (u0N : ℝ) / DBOOT) = s_r * (t - t') := by ring
              linarith only [hbase_drop, hru0, hr_alg]
            · push Not at ht'base
              unfold evalBootRows
              simp only [not_le.mpr ht'base, not_le.mpr hbase, ↓reduceIte]
              exact hrconc t' ht'base ht'_le_t
          have hF_drop_k : (k 0 : ℝ) * evalBootRows A0N S0N u0N rows t' ≤
              (k 0 : ℝ) * evalBootRows A0N S0N u0N rows t - s_r := by
            have hm := mul_le_mul_of_nonneg_left hF_drop (le_of_lt hk0_pos)
            have htd : (k 0 : ℝ) * (s_r * (t - t')) = s_r := by dsimp [t, t']; field_simp [ne_of_gt hk0_pos]; ring
            linarith only [hm, htd]
          rcases hchoice with h1ge | h2ge
          ·
            have hW1pos : (0 : ℝ) < ((colorNbhd c W 1 v).card : ℝ) :=
              lt_of_lt_of_le (mul_pos (mul_pos hl1 (Real.exp_pos _)) (by exact_mod_cast hW.card_pos)) h1ge
            have hW1ne : (colorNbhd c W 1 v).Nonempty := Finset.card_pos.mp (by exact_mod_cast hW1pos)
            have hA1 := avoids_colorNbhd hsym hA hvW 1
            have hk'sum : Function.update k 1 (k 1 - 1) 0 + Function.update k 1 (k 1 - 1) 1 + Function.update k 1 (k 1 - 1) 2 < s := by
              simp [Function.update]; omega
            have ht'10 : ((Function.update k 1 (k 1 - 1) 1 : ℝ) + (Function.update k 1 (k 1 - 1) 2 : ℝ)) ≤
                10 * (Function.update k 1 (k 1 - 1) 0 : ℝ) := by
              simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
                Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Nat.cast_sub (by omega : 1 ≤ k 1), Nat.cast_one]
              linarith
            have hih := ih _ hk'sum (colorNbhd c W 1 v) (Function.update k 1 (k 1 - 1)) rfl hW1ne hA1 l1 l2 hl1 hl2 hlsum ht'10
            simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
              Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Nat.cast_sub (by omega : 1 ≤ k 1), Nat.cast_one] at hih
            have hlog1 : Real.log W.card - s_r - Real.log (1 / l1) ≤ Real.log ((colorNbhd c W 1 v).card : ℝ) := by
              have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
              have hl := Real.log_le_log (by positivity) h1ge
              rw [Real.log_mul (by positivity) (ne_of_gt hWpos),
                Real.log_mul (ne_of_gt hl1) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hl
              have hlinv : Real.log (1 / l1) = -Real.log l1 := by rw [one_div, Real.log_inv]
              linarith
            have ht'_eq : ((k 1 : ℝ) - 1 + (k 2 : ℝ)) / (k 0 : ℝ) = t' := by dsimp [t']; ring
            rw [ht'_eq] at hih
            linarith
          ·
            have hW2pos : (0 : ℝ) < ((colorNbhd c W 2 v).card : ℝ) :=
              lt_of_lt_of_le (mul_pos (mul_pos hl2 (Real.exp_pos _)) (by exact_mod_cast hW.card_pos)) h2ge
            have hW2ne : (colorNbhd c W 2 v).Nonempty := Finset.card_pos.mp (by exact_mod_cast hW2pos)
            have hA2 := avoids_colorNbhd hsym hA hvW 2
            have hk'sum : Function.update k 2 (k 2 - 1) 0 + Function.update k 2 (k 2 - 1) 1 + Function.update k 2 (k 2 - 1) 2 < s := by
              simp [Function.update]; omega
            have ht'10 : ((Function.update k 2 (k 2 - 1) 1 : ℝ) + (Function.update k 2 (k 2 - 1) 2 : ℝ)) ≤
                10 * (Function.update k 2 (k 2 - 1) 0 : ℝ) := by
              simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
                Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), Nat.cast_sub (by omega : 1 ≤ k 2), Nat.cast_one]
              linarith
            have hih := ih _ hk'sum (colorNbhd c W 2 v) (Function.update k 2 (k 2 - 1)) rfl hW2ne hA2 l1 l2 hl1 hl2 hlsum ht'10
            simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
              Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), Nat.cast_sub (by omega : 1 ≤ k 2), Nat.cast_one] at hih
            have hlog2 : Real.log W.card - s_r - Real.log (1 / l2) ≤ Real.log ((colorNbhd c W 2 v).card : ℝ) := by
              have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
              have hl := Real.log_le_log (by positivity) h2ge
              rw [Real.log_mul (by positivity) (ne_of_gt hWpos),
                Real.log_mul (ne_of_gt hl2) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hl
              have hlinv : Real.log (1 / l2) = -Real.log l2 := by rw [one_div, Real.log_inv]
              linarith
            have ht'_eq : ((k 1 : ℝ) + ((k 2 : ℝ) - 1)) / (k 0 : ℝ) = t' := by dsimp [t']; ring
            rw [ht'_eq] at hih
            linarith

public theorem boot_line_sound {A0N S0N u0N f0N fEnd sEnd : ℤ} {rows : List BootRow}
    (hinit : checkBootInit A0N S0N u0N f0N = true)
    (hcov : checkBootChunk (sitesFromRows A0N u0N f0N rows) u0N f0N S0N rows = some (10 * DBOOT, fEnd, sEnd)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D L : ℝ),
        Real.log (11 / 10 : ℝ) < L →
        Real.log (11 : ℝ) + 10 * Real.log (11 / 10 : ℝ) < D + 10 * L →
        (∀ q ∈ sitesFromRows A0N u0N f0N rows, (q.2 : ℝ) / DFBOOT ≤ D + L * ((q.1 : ℝ) / DBOOT)) →
        ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ u v, c u v = c v u) →
          ∀ (W : Finset α) (k : Fin 3 → ℕ), W.Nonempty → Avoids c W k →
            ∀ (l1 l2 : ℝ), 0 < l1 → 0 < l2 → l1 + l2 = 1 →
              Real.log W.card ≤
                D * (k 0 : ℝ) + L * ((k 1 : ℝ) + (k 2 : ℝ)) +
                (k 1 : ℝ) * Real.log (1 / l1) + (k 2 : ℝ) * Real.log (1 / l2) + C := by
  obtain ⟨C, hCpos, hprof⟩ := boot_profile_sound hinit hcov
  obtain ⟨_, hS0, hu0_eq, hf0_eq, _⟩ := checkBootInit_sound hinit
  obtain ⟨_, _, hle_line⟩ := evalBootRows_go_props A0N S0N rows u0N f0N S0N (10 * DBOOT) fEnd sEnd hcov
  have hDR : (0 : ℝ) < DBOOT := by unfold DBOOT; norm_num
  have h10_eq : ((10 * DBOOT : ℤ) : ℝ) / DBOOT = 10 := by push_cast; field_simp [ne_of_gt hDR]
  refine ⟨C, hCpos, fun D L hL10 hDL10 hdom {α} _ c hsym W k hW hA l1 l2 hl1 hl2 hlsum => ?_⟩
  by_cases htail : 10 * (k 0 : ℝ) ≤ (k 1 : ℝ) + (k 2 : ℝ)
  · have ht := elem_entropy_tail10 hsym hW hA hl1 hl2 (le_of_eq hlsum) htail hL10 hDL10
    linarith
  · push Not at htail
    have hk0_pos : (0 : ℝ) < k 0 := by exact_mod_cast (by have := avoids_ge_two hA hW 0; omega : 0 < k 0)
    have hbd := hprof c hsym W k hW hA l1 l2 hl1 hl2 hlsum (le_of_lt htail)
    set t : ℝ := ((k 1 : ℝ) + (k 2 : ℝ)) / (k 0 : ℝ)
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht10 : t ≤ 10 := (div_le_iff₀ hk0_pos).mpr (le_of_lt htail)
    have hF_le : evalBootRows A0N S0N u0N rows t ≤ D + L * t := by
      have h0 : (A0N : ℝ) / DBOOT ≤ D + L * 0 := by
        have hm := hdom (0, A0N * 10000) (by simp [sitesFromRows])
        have hsc : ((A0N * 10000 : ℤ) : ℝ) / DFBOOT = (A0N : ℝ) / DBOOT := by unfold DFBOOT DBOOT; push_cast; ring
        rw [hsc] at hm; simp only [Int.cast_zero, zero_div, mul_zero, add_zero] at hm ⊢; exact hm
      have hu0_dom : (f0N : ℝ) / DFBOOT ≤ D + L * ((u0N : ℝ) / DBOOT) := hdom (u0N, f0N) (by simp [sitesFromRows])
      unfold evalBootRows
      by_cases hbase : t ≤ (u0N : ℝ) / DBOOT
      · simp only [hbase, ↓reduceIte]
        have hu0p : 0 < (u0N : ℝ) / DBOOT := by rw [hu0_eq]; unfold DBOOT; norm_num
        set lam : ℝ := t / ((u0N : ℝ) / DBOOT)
        have hlam0 : 0 ≤ lam := div_nonneg ht0 (le_of_lt hu0p)
        have hlam1 : lam ≤ 1 := (div_le_one hu0p).mpr hbase
        have ht_eq : t = lam * ((u0N : ℝ) / DBOOT) := by dsimp [lam]; field_simp [ne_of_gt hu0p]
        have hf_eq : (A0N : ℝ) / DBOOT + ((S0N : ℝ) / DBOOT) * t =
            (1 - lam) * ((A0N : ℝ) / DBOOT) + lam * ((f0N : ℝ) / DFBOOT) := by
          rw [hf0_eq, ht_eq]; ring
        rw [hf_eq, ht_eq]; nlinarith only [hlam0, hlam1, h0, hu0_dom]
      · push Not at hbase
        simp only [not_le.mpr hbase, ↓reduceIte]
        exact hle_line D L hu0_dom
          (fun r hr => hdom (r.uN, r.fCurN) (by simp only [sitesFromRows, List.mem_cons, List.mem_map]; exact Or.inr (Or.inr ⟨r, hr, rfl⟩)))
          t hbase (by rwa [h10_eq])
    have hmul : (k 0 : ℝ) * evalBootRows A0N S0N u0N rows t ≤ D * (k 0 : ℝ) + L * ((k 1 : ℝ) + (k 2 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hF_le (le_of_lt hk0_pos)
      have hrw : (k 0 : ℝ) * (D + L * t) = D * (k 0 : ℝ) + L * ((k 1 : ℝ) + (k 2 : ℝ)) := by
        dsimp [t]; field_simp [ne_of_gt hk0_pos]
      linarith
    linarith

end ThreeColorDiagonalRamseyImpl
