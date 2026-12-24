module

public import ThreeColorDiagonalRamseyImpl.SchurThreeCore
import ThreeColorDiagonalRamseyImpl.SchurThreeShard0
import ThreeColorDiagonalRamseyImpl.SchurThreeShard1
import ThreeColorDiagonalRamseyImpl.SchurThreeShard2
import ThreeColorDiagonalRamseyImpl.SchurThreeShard3
import ThreeColorDiagonalRamseyImpl.SchurThreeShard4
import ThreeColorDiagonalRamseyImpl.SchurThreeShard5
import ThreeColorDiagonalRamseyImpl.SchurThreeShard6
import ThreeColorDiagonalRamseyImpl.SchurThreeShard7
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp


namespace ThreeColorDiagonalRamseyImpl

@[expose] public noncomputable def evalSchur3Orbits (z1 z2 z3 : ℝ) : List (ℕ × ℕ × ℕ × ℤ) → ℝ
  | [] => 0
  | (a, b, c, w) :: rest =>
      (w : ℝ) * (z1 ^ a * z2 ^ b * z3 ^ c + z1 ^ a * z2 ^ c * z3 ^ b +
                 z1 ^ b * z2 ^ a * z3 ^ c + z1 ^ b * z2 ^ c * z3 ^ a +
                 z1 ^ c * z2 ^ a * z3 ^ b + z1 ^ c * z2 ^ b * z3 ^ a) +
        evalSchur3Orbits z1 z2 z3 rest

public theorem evalSchur3Orbits_nil (z1 z2 z3 : ℝ) : evalSchur3Orbits z1 z2 z3 [] = 0 := rfl

public theorem evalSchur3Orbits_cons (z1 z2 z3 : ℝ) (a b c : ℕ) (w : ℤ) (rest : List (ℕ × ℕ × ℕ × ℤ)) :
    evalSchur3Orbits z1 z2 z3 ((a, b, c, w) :: rest) =
      (w : ℝ) * (z1 ^ a * z2 ^ b * z3 ^ c + z1 ^ a * z2 ^ c * z3 ^ b +
                 z1 ^ b * z2 ^ a * z3 ^ c + z1 ^ b * z2 ^ c * z3 ^ a +
                 z1 ^ c * z2 ^ a * z3 ^ b + z1 ^ c * z2 ^ b * z3 ^ a) +
        evalSchur3Orbits z1 z2 z3 rest := rfl

@[expose] public def schur3Orbits : List (ℕ × ℕ × ℕ × ℤ) := [
  (1, 0, 0, 10400816569887236),
  (1, 1, 0, 7247907097675396),
  (3, 0, 0, 107672564545490),
  (2, 1, 0, 549126261207724),
  (1, 1, 1, 2570123654601672),
  (2, 1, 1, 1068435641408806),
  (4, 1, 0, 12077917739413),
  (3, 2, 0, 14298069494481),
  (3, 1, 1, 4976934484575),
  (2, 2, 1, 213213820070687),
  (5, 1, 0, 947369658735),
  (4, 1, 1, 1071624814474),
  (3, 3, 0, 1943295799527),
  (3, 2, 1, 13733857076074),
  (7, 0, 0, 1984126984),
  (6, 1, 0, 8578420304),
  (5, 2, 0, 41666666667),
  (5, 1, 1, 51120677333),
  (4, 3, 0, 69444444444),
  (4, 2, 1, 18584031534),
  (3, 3, 1, 144564230129),
  (3, 2, 2, 416666666667)
]

@[expose] public noncomputable def schur3Poly (z1 z2 z3 : ℝ) : ℝ :=
  ((1 : ℝ) / (6 * (10000000000000000 : ℝ))) * evalSchur3Orbits z1 z2 z3 schur3Orbits

@[expose] public noncomputable def schur3Buf (z1 z2 z3 : ℝ) : ℝ :=
  (1 / 10000000 : ℝ) * (
    Real.exp (-(9 / 50 : ℝ) * z1) * (500 + Real.exp ((69 / 100 : ℝ) * (z2 + z3))) +
    Real.exp (-(9 / 50 : ℝ) * z2) * (500 + Real.exp ((69 / 100 : ℝ) * (z1 + z3))) +
    Real.exp (-(9 / 50 : ℝ) * z3) * (500 + Real.exp ((69 / 100 : ℝ) * (z1 + z2))))

public theorem schur3Buf_def (z1 z2 z3 : ℝ) :
    schur3Buf z1 z2 z3 =
      (1 / 10000000 : ℝ) * (
        Real.exp (-(9 / 50 : ℝ) * z1) * (500 + Real.exp ((69 / 100 : ℝ) * (z2 + z3))) +
        Real.exp (-(9 / 50 : ℝ) * z2) * (500 + Real.exp ((69 / 100 : ℝ) * (z1 + z3))) +
        Real.exp (-(9 / 50 : ℝ) * z3) * (500 + Real.exp ((69 / 100 : ℝ) * (z1 + z2)))) := rfl

public theorem schur3Poly_eq_orbits (z1 z2 z3 : ℝ) :
    schur3Poly z1 z2 z3 = ((1 : ℝ) / (6 * (10000000000000000 : ℝ))) * evalSchur3Orbits z1 z2 z3 schur3Orbits := rfl

public theorem schur3Orbits_valid :
    schur3Orbits.all (fun t => decide (0 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 ≤ 7)) = true := by
  decide +kernel

private lemma evalSchur3Orbits_symm_12 (z1 z2 z3 : ℝ) (L : List (ℕ × ℕ × ℕ × ℤ)) :
    evalSchur3Orbits z1 z2 z3 L = evalSchur3Orbits z2 z1 z3 L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c, w⟩
    simp only [evalSchur3Orbits, ih]; ring

private lemma evalSchur3Orbits_symm_23 (z1 z2 z3 : ℝ) (L : List (ℕ × ℕ × ℕ × ℤ)) :
    evalSchur3Orbits z1 z2 z3 L = evalSchur3Orbits z1 z3 z2 L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c, w⟩
    simp only [evalSchur3Orbits, ih]; ring

private lemma schur3Poly_symm_12 (z1 z2 z3 : ℝ) : schur3Poly z1 z2 z3 = schur3Poly z2 z1 z3 := by
  unfold schur3Poly; rw [evalSchur3Orbits_symm_12]

private lemma schur3Poly_symm_23 (z1 z2 z3 : ℝ) : schur3Poly z1 z2 z3 = schur3Poly z1 z3 z2 := by
  unfold schur3Poly; rw [evalSchur3Orbits_symm_23]

private lemma schur3Buf_symm_12 (z1 z2 z3 : ℝ) : schur3Buf z1 z2 z3 = schur3Buf z2 z1 z3 := by
  dsimp [schur3Buf]; ring

private lemma schur3Buf_symm_23 (z1 z2 z3 : ℝ) : schur3Buf z1 z2 z3 = schur3Buf z1 z3 z2 := by
  dsimp [schur3Buf]; ring

private lemma schur3_bern_r0 (x t s : ℝ) :
    let v := 2 * s ^ 2
    (7169 / 10000 : ℝ) + schur3Poly x (t + (t - x) * s) (t - (t - x) * s) =
      ((1 - v) ^ 3 * schur3Q0.eval (x / 288) (t / 288) +
       3 * (1 - v) ^ 2 * v * schur3Q1.eval (x / 288) (t / 288) +
       3 * (1 - v) * v ^ 2 * schur3Q2.eval (x / 288) (t / 288) +
       v ^ 3 * schur3Q3.eval (x / 288) (t / 288)) / (ADEN3 : ℝ) := by
  dsimp [schur3Poly, evalSchur3Orbits, schur3Orbits, Poly7.eval, schur3Q0, schur3Q1, schur3Q2, schur3Q3, ADEN3]
  ring

private lemma schur3_bern_r1 (x t s : ℝ) :
    let v := 2 * s ^ 2 - 1
    (7169 / 10000 : ℝ) + schur3Poly x (t + (t - x) * s) (t - (t - x) * s) =
      ((1 - v) ^ 3 * schur3Q4.eval (x / 288) (t / 288) +
       3 * (1 - v) ^ 2 * v * schur3Q5.eval (x / 288) (t / 288) +
       3 * (1 - v) * v ^ 2 * schur3Q6.eval (x / 288) (t / 288) +
       v ^ 3 * schur3Q7.eval (x / 288) (t / 288)) / (ADEN3 : ℝ) := by
  rw [schur3_bern_r0 x t s]
  dsimp [Poly7.eval, schur3Q0, schur3Q1, schur3Q2, schur3Q3, schur3Q4, schur3Q5, schur3Q6, schur3Q7, ADEN3]
  ring

private lemma schur3Q_le_Phi (p : Poly7) (hok : checkSquare7 18 p 0 0 1 = true)
    {x t : ℝ} (hx : |x| ≤ 288) (ht : |t| ≤ 288) (hxt : x ≤ t) :
    p.eval (x / 288) (t / 288) / (ADEN3 : ℝ) ≤ schur3Phi x t := by
  have hopen : ∀ x' t' : ℝ, |x'| ≤ 288 → |t'| ≤ 288 → x' < t' →
      p.eval (x' / 288) (t' / 288) / (ADEN3 : ℝ) ≤ schur3Phi x' t' := by
    intro x' t' hx' ht' hlt
    have hξ : |x' / 288| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 288)]; exact (div_le_one (by norm_num)).mpr hx'
    have hζ : |t' / 288| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 288)]; exact (div_le_one (by norm_num)).mpr ht'
    have hX : (((0 : ℤ) : ℝ) + (N0_3 : ℝ) * (x' / 288)) / ((1 : ℤ) : ℝ) = x' := by unfold N0_3; push_cast; ring
    have hT : (((0 : ℤ) : ℝ) + (N0_3 : ℝ) * (t' / 288)) / ((1 : ℤ) : ℝ) = t' := by unfold N0_3; push_cast; ring
    have hsq := checkSquare7_sound 18 p 0 0 1 one_pos hok (x' / 288) (t' / 288) hξ hζ (by rw [hX, hT]; exact hlt)
    rw [hX, hT] at hsq; simpa using hsq
  rcases lt_or_eq_of_le hxt with hlt | rfl
  · exact hopen x t hx ht hlt
  ·
    have hcont : Continuous (fun q : ℝ × ℝ => schur3Phi q.1 q.2 - p.eval (q.1 / 288) (q.2 / 288) / (ADEN3 : ℝ)) := by
      unfold schur3Phi Poly7.eval; fun_prop
    suffices h : 0 ≤ schur3Phi x x - p.eval (x / 288) (x / 288) / (ADEN3 : ℝ) by linarith
    by_cases htop : x < 288
    ·
      let seq : ℕ → ℝ × ℝ := fun n => (x, min 288 (x + 1 / ((n : ℝ) + 1)))
      have htend : Filter.Tendsto seq Filter.atTop (nhds (x, x)) := by
        refine tendsto_const_nhds.prodMk_nhds ?_
        have h1 : Filter.Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (x + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        have h2 := tendsto_const_nhds (x := (288 : ℝ)).min h1
        rwa [min_eq_right (le_of_lt htop)] at h2
      have hnonneg : ∀ n : ℕ, 0 ≤ schur3Phi (seq n).1 (seq n).2 - p.eval ((seq n).1 / 288) ((seq n).2 / 288) / (ADEN3 : ℝ) := by
        intro n; dsimp [seq]
        have hlt_n : x < min 288 (x + 1 / ((n : ℝ) + 1)) := lt_min htop (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        have hbd_n : |min 288 (x + 1 / ((n : ℝ) + 1))| ≤ 288 := by
          rw [abs_le]; constructor <;> [linarith [(abs_le.mp hx).1, hlt_n]; exact min_le_left _ _]
        linarith [hopen x (min 288 (x + 1 / ((n : ℝ) + 1))) hx hbd_n hlt_n]
      exact ge_of_tendsto (hcont.continuousAt.tendsto.comp htend) (Filter.Eventually.of_forall hnonneg)
    ·
      have hx288 : x = 288 := le_antisymm (abs_le.mp hx).2 (not_lt.mp htop)
      subst hx288
      let seq : ℕ → ℝ × ℝ := fun n => (288 - 1 / ((n : ℝ) + 1), 288)
      have htend : Filter.Tendsto seq Filter.atTop (nhds (288, 288)) := by
        refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
        have h1 : Filter.Tendsto (fun n : ℕ => (288 : ℝ) - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (288 - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h1
      have hnonneg : ∀ n : ℕ, 0 ≤ schur3Phi (seq n).1 (seq n).2 - p.eval ((seq n).1 / 288) ((seq n).2 / 288) / (ADEN3 : ℝ) := by
        intro n; dsimp [seq]
        have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have hlt_n : (288 : ℝ) - 1 / ((n : ℝ) + 1) < 288 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        have hbd_n : |(288 : ℝ) - 1 / ((n : ℝ) + 1)| ≤ 288 := by rw [abs_le]; constructor <;> linarith
        linarith [hopen (288 - 1 / ((n : ℝ) + 1)) 288 hbd_n (by norm_num) hlt_n]
      exact ge_of_tendsto (hcont.continuousAt.tendsto.comp htend) (Filter.Eventually.of_forall hnonneg)

private lemma exp_div_pow7_mono {α x0 x : ℝ} (hx0 : 0 < x0) (hα : 7 < α * x0) (hx : x0 ≤ x) :
    Real.exp (α * x0) / x0 ^ 7 ≤ Real.exp (α * x) / x ^ 7 := by
  have hxpos : 0 < x := lt_of_lt_of_le hx0 hx
  have hd : ∀ y ∈ Set.Ici x0, HasDerivAt (fun t => α * t - 7 * Real.log t) (α - 7 / y) y := by
    intro y hy
    have hypos : 0 < y := lt_of_lt_of_le hx0 hy
    have h : HasDerivAt (fun t => α * t - 7 * Real.log t) (α * 1 - 7 * y⁻¹) y :=
      ((hasDerivAt_id y).const_mul α).sub ((Real.hasDerivAt_log (ne_of_gt hypos)).const_mul 7)
    rwa [mul_one, ← div_eq_mul_inv] at h
  have hmono : MonotoneOn (fun t => α * t - 7 * Real.log t) (Set.Ici x0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy' : x0 ≤ y := interior_subset hy
        rw [(hd y hy').deriv]
        have : 7 / y ≤ 7 / x0 := div_le_div_of_nonneg_left (by norm_num) hx0 hy'
        have : 7 / x0 < α := (div_lt_iff₀ hx0).mpr hα
        linarith)
  have hexp := Real.exp_le_exp.mpr (hmono (le_rfl : x0 ∈ Set.Ici x0) hx hx)
  have hrew : ∀ y : ℝ, 0 < y → Real.exp (α * y - 7 * Real.log y) = Real.exp (α * y) / y ^ 7 := by
    intro y hy; rw [Real.exp_sub, show (7 : ℝ) * Real.log y = ((7 : ℕ) : ℝ) * Real.log y by norm_num, Real.exp_nat_mul, Real.exp_log hy]
  rw [hrew x0 hx0, hrew x hxpos] at hexp; exact hexp

private def schur3TailInt : List (ℕ × ℕ × ℕ × ℤ) → ℤ
  | [] => 0
  | (a, b, c, w) :: rest => w * (3 * 288 : ℤ) ^ (a + b + c) + schur3TailInt rest

private theorem schur3_tail_sum_ok :
    (7169 : ℤ) * 1000000000000 + schur3TailInt schur3Orbits ≤ 277978819945207941985965191687552 := by
  decide +kernel

private theorem schur3_tail_x_ok : (277978819945207941985965191687552 : ℤ) * 10000000 * DBOX3 < 500 * 10000000000000000 * expLB (9 * 288) 50 12 DBOX3 := by decide +kernel
private theorem schur3_tail_t1_ok : (277978819945207941985965191687552 : ℤ) * DBOX3 < 10000000000000000 * expLB (3 * 288) 5 12 DBOX3 := by decide +kernel
private theorem schur3_tail_t2_ok : (277978819945207941985965191687552 : ℤ) * 10000000 * DBOX3 < 10000000000000000 * expLB (69 * 288) 50 12 DBOX3 := by decide +kernel

private theorem schur3_lm1_ok : (29 : ℤ) * DBOX3 ≤ (1550 : ℤ) * expLB (-397871435) (100000000) 12 DBOX3 := by decide +kernel
private theorem schur3_ln1_ok : (59 : ℤ) * DBOX3 ≤ (50 : ℤ) * expLB (16551446) (100000000) 12 DBOX3 := by decide +kernel
private theorem schur3_lm2_ok : (14761 : ℤ) * DBOX3 ≤ (3100 : ℤ) * expLB (156058648) (100000000) 12 DBOX3 := by decide +kernel
private theorem schur3_ln2_ok : (31 : ℤ) * DBOX3 ≤ (100 : ℤ) * expLB (-117118296) (100000000) 12 DBOX3 := by decide +kernel
private theorem schur3_eb1_pos : (0 : ℤ) < expLB (-2916427732569) (5000000000000) 12 DBOX3 := by decide +kernel
private theorem schur3_eb2_pos : (0 : ℤ) < expLB (-7005281557973) (1000000000000) 12 DBOX3 := by decide +kernel
private theorem schur3_fee_ok : 3 * (500 * DBOX3 * expLB (-7005281557973) (1000000000000) 12 DBOX3 + DBOX3 * expLB (-2916427732569) (5000000000000) 12 DBOX3) * 10000 < 7 * 10000000 * expLB (-2916427732569) (5000000000000) 12 DBOX3 * expLB (-7005281557973) (1000000000000) 12 DBOX3 := by decide +kernel

private lemma schur3_tail_bound {x y1 y2 t : ℝ} (hxy2 : x ≤ y2) (hy21 : y2 ≤ y1)
    (ht : (y1 + y2) / 2 = t) (hr : 288 ≤ max |x| |t|) :
    (7169 / 10000 : ℝ) + schur3Poly x y1 y2 ≤ schur3Phi x t := by
  set r : ℝ := max |x| |t|
  have hrpos : 0 < r := by linarith
  have hxt : x ≤ t := by linarith
  have hx_le : |x| ≤ r := le_max_left _ _
  have ht_le : |t| ≤ r := le_max_right _ _
  have hy1_le : |y1| ≤ 3 * r := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hx_le).1, (abs_le.mp ht_le).2]
  have hy2_le : |y2| ≤ 3 * r := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hx_le).1, (abs_le.mp ht_le).2]
  have hx_3r : |x| ≤ 3 * r := by linarith
  have hmon : ∀ (a b c : ℕ), 1 ≤ a + b + c → a + b + c ≤ 7 →
      x ^ a * y1 ^ b * y2 ^ c ≤ (3 * 288 : ℝ) ^ (a + b + c) * (r / 288) ^ 7 := by
    intro a b c _ hd7
    have h1 : |x ^ a * y1 ^ b * y2 ^ c| ≤ (3 * r) ^ (a + b + c) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, pow_add, pow_add]
      have ha := pow_le_pow_left₀ (abs_nonneg x) hx_3r a
      have hb := pow_le_pow_left₀ (abs_nonneg y1) hy1_le b
      have hc := pow_le_pow_left₀ (abs_nonneg y2) hy2_le c
      exact mul_le_mul (mul_le_mul ha hb (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by positivity) _)) hc (pow_nonneg (abs_nonneg _) _) (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _))
    have h2 : (3 * r) ^ (a + b + c) = (3 * 288 : ℝ) ^ (a + b + c) * (r / 288) ^ (a + b + c) := by
      rw [← mul_pow]; congr 1; ring
    have hrat1 : 1 ≤ r / 288 := (one_le_div (by norm_num)).mpr hr
    have h3 : (r / 288) ^ (a + b + c) ≤ (r / 288) ^ 7 := pow_le_pow_right₀ hrat1 hd7
    have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 * 288) (a + b + c))
    linarith [(abs_le.mp h1).2]
  have hpoly_ub : (7169 / 10000 : ℝ) + schur3Poly x y1 y2 ≤ ((277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ)) * (r / 288) ^ 7 := by
    have hrat7 : 1 ≤ (r / 288) ^ 7 := one_le_pow₀ ((one_le_div (by norm_num)).mpr hr)
    have hsym_ub : ∀ (a b c : ℕ), a + b + c ≤ 7 →
        x ^ a * y1 ^ b * y2 ^ c + x ^ a * y2 ^ b * y1 ^ c + y1 ^ a * x ^ b * y2 ^ c +
        y1 ^ a * y2 ^ b * x ^ c + y2 ^ a * x ^ b * y1 ^ c + y2 ^ a * y1 ^ b * x ^ c ≤
        6 * (3 * 288 : ℝ) ^ (a + b + c) * (r / 288) ^ 7 := by
      intro a b c hhi
      have hgen : ∀ (u v w : ℝ) (i j k : ℕ), |u| ≤ 3 * r → |v| ≤ 3 * r → |w| ≤ 3 * r → i + j + k = a + b + c →
          u ^ i * v ^ j * w ^ k ≤ (3 * 288 : ℝ) ^ (a + b + c) * (r / 288) ^ 7 := by
        intro u v w i j k hu hv hw hdeg
        have h1 : |u ^ i * v ^ j * w ^ k| ≤ (3 * r) ^ (a + b + c) := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, ← hdeg, pow_add, pow_add]
          exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu _) (pow_le_pow_left₀ (abs_nonneg _) hv _) (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by positivity) _))
            (pow_le_pow_left₀ (abs_nonneg _) hw _) (pow_nonneg (abs_nonneg _) _) (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _))
        have h2 : (3 * r) ^ (a + b + c) = (3 * 288 : ℝ) ^ (a + b + c) * (r / 288) ^ (a + b + c) := by
          rw [← mul_pow]; congr 1; ring
        have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_div (by norm_num)).mpr hr) hhi) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 * 288) (a + b + c))
        linarith [(abs_le.mp h1).2]
      have p1 := hgen x y1 y2 a b c hx_3r hy1_le hy2_le rfl
      have p2 := hgen x y2 y1 a b c hx_3r hy2_le hy1_le rfl
      have p3 := hgen y1 x y2 a b c hy1_le hx_3r hy2_le rfl
      have p4 := hgen y1 y2 x a b c hy1_le hy2_le hx_3r rfl
      have p5 := hgen y2 x y1 a b c hy2_le hx_3r hy1_le rfl
      have p6 := hgen y2 y1 x a b c hy2_le hy1_le hx_3r rfl
      linarith
    have horb_ub : ∀ L : List (ℕ × ℕ × ℕ × ℤ),
        L.all (fun t => decide (0 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 ≤ 7)) = true →
        evalSchur3Orbits x y1 y2 L ≤ 6 * (schur3TailInt L : ℝ) * (r / 288) ^ 7 := by
      intro L
      induction L with
      | nil => intro _; simp [evalSchur3Orbits, schur3TailInt]
      | cons hd tl ih =>
        rcases hd with ⟨a, b, c, w⟩
        intro hall
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
        have htl := ih hall.2
        have hterm := mul_le_mul_of_nonneg_left (hsym_ub a b c hall.1.2) (by exact_mod_cast hall.1.1 : (0 : ℝ) ≤ w)
        simp only [evalSchur3Orbits, schur3TailInt]
        push_cast
        linarith
    have horb := horb_ub schur3Orbits schur3Orbits_valid
    have hsumR : (7169 : ℝ) * 1000000000000 + (schur3TailInt schur3Orbits : ℝ) ≤ 277978819945207941985965191687552 := by
      exact_mod_cast schur3_tail_sum_ok
    have hpoly_le : schur3Poly x y1 y2 ≤ ((schur3TailInt schur3Orbits : ℝ) / (10000000000000000 : ℝ)) * (r / 288) ^ 7 := by
      unfold schur3Poly
      nlinarith
    have hconst : (7169 / 10000 : ℝ) ≤ ((7169 : ℝ) * 1000000000000 / (10000000000000000 : ℝ)) * (r / 288) ^ 7 := by
      nlinarith
    have hpow_nn : 0 ≤ (r / 288) ^ 7 := by positivity
    nlinarith
  have hDBOX : (0 : ℤ) < DBOX3 := by unfold DBOX3; positivity
  have hDBOXR : (0 : ℝ) < DBOX3 := by exact_mod_cast hDBOX
  have hstep_tail : ∀ (α w_c : ℝ), 0 < w_c → 7 < α * 288 →
      ((277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ)) ≤ w_c * Real.exp (α * 288) →
      ((277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ)) * (r / 288) ^ 7 ≤ w_c * Real.exp (α * r) := by
    intro α w_c hwc hα h0
    have hm := exp_div_pow7_mono (by norm_num : (0 : ℝ) < 288) hα hr
    have h1 := mul_le_mul_of_nonneg_left hm (le_of_lt hwc)
    have h2 : ((277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ)) / (288 : ℝ) ^ 7 ≤ w_c * (Real.exp (α * 288) / (288 : ℝ) ^ 7) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h0 (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (le_trans h2 h1) (le_of_lt (pow_pos hrpos 7))
    rw [← mul_div_assoc, div_mul_cancel₀ _ (ne_of_gt (pow_pos hrpos 7))] at h3
    have hrew : ((277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ)) / (288 : ℝ) ^ 7 * r ^ 7 = ((277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ)) * (r / 288) ^ 7 := by
      rw [div_pow]; ring
    linarith
  have hbranch : x = -r ∨ (t = r ∧ 0 ≤ x) ∨ (t = r ∧ x < 0) := by
    rcases max_choice |x| |t| with hrx | hrt
    · rcases abs_choice x with hxp | hxn
      · have hx_eq : x = r := by linarith
        have ht_eq : t = r := le_antisymm (abs_le.mp ht_le).2 (by linarith)
        exact Or.inr (Or.inl ⟨ht_eq, by linarith⟩)
      · exact Or.inl (by linarith)
    · rcases abs_choice t with htp | htn
      · have ht_eq : t = r := by linarith
        rcases le_or_gt 0 x with hxp | hxn
        · exact Or.inr (Or.inl ⟨ht_eq, hxp⟩)
        · exact Or.inr (Or.inr ⟨ht_eq, hxn⟩)
      · exact Or.inl (le_antisymm (by linarith) (abs_le.mp hx_le).1)
  rcases hbranch with hx_neg | ⟨ht_pos, hx0⟩ | ⟨ht_pos, hx0⟩
  ·
    have hlb := expLB_div_le_exp (9 * 288) 50 12 DBOX3 (by decide) hDBOX
    have harg : ((9 * 288 : ℤ) : ℝ) / ((50 : ℤ) : ℝ) = (9 / 50 : ℝ) * 288 := by norm_num
    rw [harg] at hlb
    have hI : (277978819945207941985965191687552 : ℝ) * 10000000 * DBOX3 < 500 * (10000000000000000 : ℝ) * (expLB (9 * 288) 50 12 DBOX3 : ℝ) := by
      exact_mod_cast schur3_tail_x_ok
    have hbase : (277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ) ≤ (500 / 10000000 : ℝ) * Real.exp ((9 / 50 : ℝ) * 288) := by
      have h1 : (277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ) < (500 / 10000000 : ℝ) * ((expLB (9 * 288) 50 12 DBOX3 : ℝ) / DBOX3) := by
        rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      nlinarith
    have hdom := hstep_tail (9 / 50) (500 / 10000000) (by norm_num) (by norm_num) hbase
    have hPhi_ge : (500 / 10000000 : ℝ) * Real.exp ((9 / 50 : ℝ) * r) ≤ schur3Phi x t := by
      dsimp [schur3Phi]; rw [hx_neg]
      have : -(9 / 50 : ℝ) * -r = (9 / 50 : ℝ) * r := by ring
      rw [this]; nlinarith [Real.exp_pos (-r + (3 / 5 : ℝ) * t), Real.exp_pos ((9 / 50 : ℝ) * r), Real.exp_pos ((69 / 50 : ℝ) * t)]
    linarith
  ·
    have hlb := expLB_div_le_exp (3 * 288) 5 12 DBOX3 (by decide) hDBOX
    have harg : ((3 * 288 : ℤ) : ℝ) / ((5 : ℤ) : ℝ) = (3 / 5 : ℝ) * 288 := by norm_num
    rw [harg] at hlb
    have hI : (277978819945207941985965191687552 : ℝ) * DBOX3 < (10000000000000000 : ℝ) * (expLB (3 * 288) 5 12 DBOX3 : ℝ) := by
      exact_mod_cast schur3_tail_t1_ok
    have hbase : (277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ) ≤ 1 * Real.exp ((3 / 5 : ℝ) * 288) := by
      have h1 : (277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ) < (expLB (3 * 288) 5 12 DBOX3 : ℝ) / DBOX3 := by
        rw [div_lt_div_iff₀ (by positivity) hDBOXR]; linarith
      linarith
    have hdom := hstep_tail (3 / 5) 1 one_pos (by norm_num) hbase
    have hPhi_ge : 1 * Real.exp ((3 / 5 : ℝ) * r) ≤ schur3Phi x t := by
      dsimp [schur3Phi]; rw [ht_pos, one_mul]
      have h1 : Real.exp ((3 / 5 : ℝ) * r) ≤ Real.exp (x + (3 / 5 : ℝ) * r) := Real.exp_le_exp.mpr (by linarith)
      have h2 : 0 ≤ (1 / 10000000 : ℝ) * Real.exp (-(9 / 50 : ℝ) * x) * (500 + Real.exp ((69 / 50 : ℝ) * r)) := by positivity
      linarith
    linarith
  ·
    have hlb := expLB_div_le_exp (69 * 288) 50 12 DBOX3 (by decide) hDBOX
    have harg : ((69 * 288 : ℤ) : ℝ) / ((50 : ℤ) : ℝ) = (69 / 50 : ℝ) * 288 := by norm_num
    rw [harg] at hlb
    have hI : (277978819945207941985965191687552 : ℝ) * 10000000 * DBOX3 < (10000000000000000 : ℝ) * (expLB (69 * 288) 50 12 DBOX3 : ℝ) := by
      exact_mod_cast schur3_tail_t2_ok
    have hbase : (277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ) ≤ (1 / 10000000 : ℝ) * Real.exp ((69 / 50 : ℝ) * 288) := by
      have h1 : (277978819945207941985965191687552 : ℝ) / (10000000000000000 : ℝ) < (1 / 10000000 : ℝ) * ((expLB (69 * 288) 50 12 DBOX3 : ℝ) / DBOX3) := by
        rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      nlinarith
    have hdom := hstep_tail (69 / 50) (1 / 10000000) (by norm_num) (by norm_num) hbase
    have hPhi_ge : (1 / 10000000 : ℝ) * Real.exp ((69 / 50 : ℝ) * r) ≤ schur3Phi x t := by
      dsimp [schur3Phi]; rw [ht_pos]
      have hge1 : 1 ≤ Real.exp (-(9 / 50 : ℝ) * x) := Real.one_le_exp (by nlinarith)
      have hbuf2 : (1 / 10000000 : ℝ) * Real.exp ((69 / 50 : ℝ) * r) ≤ (1 / 10000000 : ℝ) * Real.exp (-(9 / 50 : ℝ) * x) * (500 + Real.exp ((69 / 50 : ℝ) * r)) := by
        nlinarith [Real.exp_pos ((69 / 50 : ℝ) * r)]
      linarith [Real.exp_pos (x + (3 / 5 : ℝ) * r)]
    linarith

public theorem schur3_univ_sound :
    (∀ p1 p2 p3 J1 J2 J3 : ℝ,
      (31 / 200 : ℝ) < p1 → p1 < 1 → (31 / 200 : ℝ) < p2 → p2 < 1 → (31 / 200 : ℝ) < p3 → p3 < 1 →
      0 < J1 → J1 ≤ 19 / 5 → 0 < J2 → J2 ≤ 19 / 5 → 0 < J3 → J3 ≤ 19 / 5 →
      (-p1 ≤ (1 - p1) * (-(9 / 50 : ℝ)) ∧ -p2 ≤ (1 - p2) * (-(9 / 50 : ℝ)) ∧ -p3 ≤ (1 - p3) * (-(9 / 50 : ℝ))) ∧
      (1 / 10000000 : ℝ) * (
        500 * (Real.exp (J1 * divK p1 (-(9 / 50))) + Real.exp (J2 * divK p2 (-(9 / 50))) + Real.exp (J3 * divK p3 (-(9 / 50)))) +
        Real.exp (J1 * divK p1 (-(9 / 50)) + J2 * divK p2 (69 / 100) + J3 * divK p3 (69 / 100)) +
        Real.exp (J2 * divK p2 (-(9 / 50)) + J1 * divK p1 (69 / 100) + J3 * divK p3 (69 / 100)) +
        Real.exp (J3 * divK p3 (-(9 / 50)) + J1 * divK p1 (69 / 100) + J2 * divK p2 (69 / 100))) <
        (7169 / 10000 : ℝ) - (3581 / 5000 : ℝ)) ∧
    (∀ z1 z2 z3 : ℝ,
      (7169 / 10000 : ℝ) + schur3Poly z1 z2 z3 ≤ Real.exp (z1 + (3 / 10 : ℝ) * (z2 + z3)) + schur3Buf z1 z2 z3 ∧
      (7169 / 10000 : ℝ) + schur3Poly z1 z2 z3 ≤ Real.exp (z2 + (3 / 10 : ℝ) * (z1 + z3)) + schur3Buf z1 z2 z3 ∧
      (7169 / 10000 : ℝ) + schur3Poly z1 z2 z3 ≤ Real.exp (z3 + (3 / 10 : ℝ) * (z1 + z2)) + schur3Buf z1 z2 z3) := by
  constructor
  ·
    intro p1 p2 p3 J1 J2 J3 hp1l hp1u hp2l hp2u hp3l hp3u hJ1l hJ1u hJ2l hJ2u hJ3l hJ3u
    have hadm : ∀ p : ℝ, (31 / 200 : ℝ) < p → -p ≤ (1 - p) * (-(9 / 50 : ℝ)) := fun p hp => by linarith
    refine ⟨⟨hadm p1 hp1l, hadm p2 hp2l, hadm p3 hp3l⟩, ?_⟩
    have hDBOX : (0 : ℤ) < DBOX3 := by unfold DBOX3; positivity
    have hlm1 : Real.log (29 / 1550 : ℝ) ≤ (-397871435 / 100000000 : ℝ) := by
      have h := log_le_of_expLB (by norm_num : (0 : ℝ) < 29 / 1550) (-397871435) (100000000) 12 DBOX3 (by decide) hDBOX (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 1550)]
        have hI : (29 : ℝ) * (DBOX3 : ℝ) ≤ (1550 : ℝ) * (expLB (-397871435) 100000000 12 DBOX3 : ℝ) := by exact_mod_cast schur3_lm1_ok
        linarith)
      simpa using h
    have hln1 : Real.log (59 / 50 : ℝ) ≤ (16551446 / 100000000 : ℝ) := by
      have h := log_le_of_expLB (by norm_num : (0 : ℝ) < 59 / 50) (16551446) (100000000) 12 DBOX3 (by decide) hDBOX (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 50)]
        have hI : (59 : ℝ) * (DBOX3 : ℝ) ≤ (50 : ℝ) * (expLB 16551446 100000000 12 DBOX3 : ℝ) := by exact_mod_cast schur3_ln1_ok
        linarith)
      simpa using h
    have hlm2 : Real.log (14761 / 3100 : ℝ) ≤ (156058648 / 100000000 : ℝ) := by
      have h := log_le_of_expLB (by norm_num : (0 : ℝ) < 14761 / 3100) (156058648) (100000000) 12 DBOX3 (by decide) hDBOX (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 3100)]
        have hI : (14761 : ℝ) * (DBOX3 : ℝ) ≤ (3100 : ℝ) * (expLB 156058648 100000000 12 DBOX3 : ℝ) := by exact_mod_cast schur3_lm2_ok
        linarith)
      simpa using h
    have hln2 : Real.log (31 / 100 : ℝ) ≤ (-117118296 / 100000000 : ℝ) := by
      have h := log_le_of_expLB (by norm_num : (0 : ℝ) < 31 / 100) (-117118296) (100000000) 12 DBOX3 (by decide) hDBOX (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 100)]
        have hI : (31 : ℝ) * (DBOX3 : ℝ) ≤ (100 : ℝ) * (expLB (-117118296) 100000000 12 DBOX3 : ℝ) := by exact_mod_cast schur3_ln2_ok
        linarith)
      simpa using h
    have hdneg_st : divK (31 / 200) (-(9 / 50)) ≤ (153496196451 / 1000000000000 : ℝ) := by
      rw [divK_def, ite_eq_right (by norm_num)]
      have hm : (1 : ℝ) - -(9 / 50) + -(9 / 50) / (31 / 200) = (29 / 1550 : ℝ) := by norm_num
      have hn : (1 : ℝ) - -(9 / 50) = (59 / 50 : ℝ) := by norm_num
      rw [hm, hn]; nlinarith
    have hdpos_st : divK (31 / 200) (69 / 100) ≤ (105624934399 / 125000000000 : ℝ) := by
      rw [divK_def, ite_eq_right (by norm_num)]
      have hm : (1 : ℝ) - (69 / 100) + (69 / 100) / (31 / 200) = (14761 / 3100 : ℝ) := by norm_num
      have hn : (1 : ℝ) - (69 / 100) = (31 / 100 : ℝ) := by norm_num
      rw [hm, hn]; nlinarith
    have hneg_p : ∀ p J : ℝ, (31 / 200 : ℝ) < p → p < 1 → 0 < J → J ≤ 19 / 5 →
        J * divK p (-(9 / 50)) ≤ (2916427732569 / 5000000000000 : ℝ) := by
      intro p J hpl hpu hJl hJu
      have hanti := divK_antitone_p (t := -(9 / 50 : ℝ)) (by norm_num : (0 : ℝ) < 31 / 200) (le_of_lt hpl) (le_of_lt hpu) (by norm_num) (by norm_num)
      have hnn := divK_nonneg (lt_trans (by norm_num) hpl) (le_of_lt hpu) (hadm p hpl) (by norm_num)
      nlinarith
    have hpos_p : ∀ p J : ℝ, (31 / 200 : ℝ) < p → p < 1 → 0 < J → J ≤ 19 / 5 →
        J * divK p (69 / 100) ≤ (19 / 5 : ℝ) * (105624934399 / 125000000000 : ℝ) := by
      intro p J hpl hpu hJl hJu
      have hanti := divK_antitone_p (t := (69 / 100 : ℝ)) (by norm_num : (0 : ℝ) < 31 / 200) (le_of_lt hpl) (le_of_lt hpu) (by norm_num) (by norm_num)
      have hnn := divK_nonneg (t := (69 / 100 : ℝ)) (lt_trans (by norm_num) hpl) (le_of_lt hpu) (by linarith) (by norm_num)
      nlinarith
    have he1_ub := exp_le_div_expLB (2916427732569) (5000000000000) 12 DBOX3 (by decide) hDBOX schur3_eb1_pos
    have he2_ub := exp_le_div_expLB (7005281557973) (1000000000000) 12 DBOX3 (by decide) hDBOX schur3_eb2_pos
    have hA1 := le_trans (Real.exp_le_exp.mpr (hneg_p p1 J1 hp1l hp1u hJ1l hJ1u)) (by simpa using he1_ub)
    have hA2 := le_trans (Real.exp_le_exp.mpr (hneg_p p2 J2 hp2l hp2u hJ2l hJ2u)) (by simpa using he1_ub)
    have hA3 := le_trans (Real.exp_le_exp.mpr (hneg_p p3 J3 hp3l hp3u hJ3l hJ3u)) (by simpa using he1_ub)
    have hB1 : Real.exp (J1 * divK p1 (-(9 / 50)) + J2 * divK p2 (69 / 100) + J3 * divK p3 (69 / 100)) ≤ (DBOX3 : ℝ) / (expLB (-7005281557973) (1000000000000) 12 DBOX3 : ℝ) := by
      have hsum : J1 * divK p1 (-(9 / 50)) + J2 * divK p2 (69 / 100) + J3 * divK p3 (69 / 100) ≤ (7005281557973 / 1000000000000 : ℝ) := by
        linarith [hneg_p p1 J1 hp1l hp1u hJ1l hJ1u, hpos_p p2 J2 hp2l hp2u hJ2l hJ2u, hpos_p p3 J3 hp3l hp3u hJ3l hJ3u]
      exact le_trans (Real.exp_le_exp.mpr hsum) (by simpa using he2_ub)
    have hB2 : Real.exp (J2 * divK p2 (-(9 / 50)) + J1 * divK p1 (69 / 100) + J3 * divK p3 (69 / 100)) ≤ (DBOX3 : ℝ) / (expLB (-7005281557973) (1000000000000) 12 DBOX3 : ℝ) := by
      have hsum : J2 * divK p2 (-(9 / 50)) + J1 * divK p1 (69 / 100) + J3 * divK p3 (69 / 100) ≤ (7005281557973 / 1000000000000 : ℝ) := by
        linarith [hneg_p p2 J2 hp2l hp2u hJ2l hJ2u, hpos_p p1 J1 hp1l hp1u hJ1l hJ1u, hpos_p p3 J3 hp3l hp3u hJ3l hJ3u]
      exact le_trans (Real.exp_le_exp.mpr hsum) (by simpa using he2_ub)
    have hB3 : Real.exp (J3 * divK p3 (-(9 / 50)) + J1 * divK p1 (69 / 100) + J2 * divK p2 (69 / 100)) ≤ (DBOX3 : ℝ) / (expLB (-7005281557973) (1000000000000) 12 DBOX3 : ℝ) := by
      have hsum : J3 * divK p3 (-(9 / 50)) + J1 * divK p1 (69 / 100) + J2 * divK p2 (69 / 100) ≤ (7005281557973 / 1000000000000 : ℝ) := by
        linarith [hneg_p p3 J3 hp3l hp3u hJ3l hJ3u, hpos_p p1 J1 hp1l hp1u hJ1l hJ1u, hpos_p p2 J2 hp2l hp2u hJ2l hJ2u]
      exact le_trans (Real.exp_le_exp.mpr hsum) (by simpa using he2_ub)
    have heb1R : (0 : ℝ) < (expLB (-2916427732569) (5000000000000) 12 DBOX3 : ℝ) := by exact_mod_cast schur3_eb1_pos
    have heb2R : (0 : ℝ) < (expLB (-7005281557973) (1000000000000) 12 DBOX3 : ℝ) := by exact_mod_cast schur3_eb2_pos
    have hfeeR : (1 / 10000000 : ℝ) * (500 * (3 * ((DBOX3 : ℝ) / (expLB (-2916427732569) (5000000000000) 12 DBOX3 : ℝ))) + 3 * ((DBOX3 : ℝ) / (expLB (-7005281557973) (1000000000000) 12 DBOX3 : ℝ))) < (7169 / 10000 : ℝ) - (3581 / 5000 : ℝ) := by
      have hI : (3 : ℝ) * (500 * (DBOX3 : ℝ) * (expLB (-7005281557973) (1000000000000) 12 DBOX3 : ℝ) + (DBOX3 : ℝ) * (expLB (-2916427732569) (5000000000000) 12 DBOX3 : ℝ)) * 10000 < 7 * 10000000 * (expLB (-2916427732569) (5000000000000) 12 DBOX3 : ℝ) * (expLB (-7005281557973) (1000000000000) 12 DBOX3 : ℝ) := by exact_mod_cast schur3_fee_ok
      have hrew : (1 / 10000000 : ℝ) * (500 * (3 * ((DBOX3 : ℝ) / (expLB (-2916427732569) (5000000000000) 12 DBOX3 : ℝ))) + 3 * ((DBOX3 : ℝ) / (expLB (-7005281557973) (1000000000000) 12 DBOX3 : ℝ))) =
          (3 * (500 * (DBOX3 : ℝ) * (expLB (-7005281557973) (1000000000000) 12 DBOX3 : ℝ) + (DBOX3 : ℝ) * (expLB (-2916427732569) (5000000000000) 12 DBOX3 : ℝ))) / (10000000 * (expLB (-2916427732569) (5000000000000) 12 DBOX3 : ℝ) * (expLB (-7005281557973) (1000000000000) 12 DBOX3 : ℝ)) := by
        field_simp [ne_of_gt heb1R, ne_of_gt heb2R]
      rw [hrew, show (7169 / 10000 : ℝ) - (3581 / 5000 : ℝ) = 7 / 10000 by norm_num, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  ·
    have hsorted : ∀ x y1 y2 : ℝ, x ≤ y2 → y2 ≤ y1 → (7169 / 10000 : ℝ) + schur3Poly x y1 y2 ≤ schur3Phi x ((y1 + y2) / 2) := by
      intro x y1 y2 hxy2 hy21
      set t : ℝ := (y1 + y2) / 2
      by_cases htail : 288 ≤ max |x| |t|
      · exact schur3_tail_bound hxy2 hy21 rfl htail
      · push Not at htail
        have hx_bd : |x| ≤ 288 := le_of_lt (lt_of_le_of_lt (le_max_left _ _) htail)
        have ht_bd : |t| ≤ 288 := le_of_lt (lt_of_le_of_lt (le_max_right _ _) htail)
        have hxt : x ≤ t := by dsimp [t]; linarith
        set s : ℝ := if t = x then 0 else (y1 - t) / (t - x)
        have hs0 : 0 ≤ s := by
          dsimp [s]; split_ifs with h
          · exact le_rfl
          · exact div_nonneg (by dsimp [t]; linarith) (le_of_lt (sub_pos.mpr (lt_of_le_of_ne hxt (Ne.symm h))))
        have hs1 : s ≤ 1 := by
          dsimp [s]; split_ifs with h
          · norm_num
          · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne hxt (Ne.symm h)))]; dsimp [t]; linarith
        have hy1_eq : y1 = t + (t - x) * s := by
          dsimp [s]; split_ifs with h
          · dsimp [t] at h ⊢; linarith
          · field_simp [sub_ne_zero.mpr h]; ring
        have hy2_eq : y2 = t - (t - x) * s := by
          dsimp [s]; split_ifs with h
          · dsimp [t] at h ⊢; linarith
          · have : y2 = 2 * t - y1 := by dsimp [t]; ring
            rw [this]; field_simp [sub_ne_zero.mpr h]; ring
        rw [hy1_eq, hy2_eq]
        have hs2_le1 : s ^ 2 ≤ 1 := by nlinarith
        by_cases hhalf : s ^ 2 ≤ 1 / 2
        · rw [schur3_bern_r0 x t s]
          set v : ℝ := 2 * s ^ 2
          have hv0 : 0 ≤ v := by dsimp [v]; positivity
          have hv1 : v ≤ 1 := by dsimp [v]; linarith
          have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv1
          have hq0 := schur3Q_le_Phi schur3Q0 schur3Q0_ok hx_bd ht_bd hxt
          have hq1 := schur3Q_le_Phi schur3Q1 schur3Q1_ok hx_bd ht_bd hxt
          have hq2 := schur3Q_le_Phi schur3Q2 schur3Q2_ok hx_bd ht_bd hxt
          have hq3 := schur3Q_le_Phi schur3Q3 schur3Q3_ok hx_bd ht_bd hxt
          have hsumw : (1 - v) ^ 3 + 3 * (1 - v) ^ 2 * v + 3 * (1 - v) * v ^ 2 + v ^ 3 = 1 := by ring
          have hdiv : ((1 - v) ^ 3 * schur3Q0.eval (x / 288) (t / 288) + 3 * (1 - v) ^ 2 * v * schur3Q1.eval (x / 288) (t / 288) + 3 * (1 - v) * v ^ 2 * schur3Q2.eval (x / 288) (t / 288) + v ^ 3 * schur3Q3.eval (x / 288) (t / 288)) / (ADEN3 : ℝ) =
              (1 - v) ^ 3 * (schur3Q0.eval (x / 288) (t / 288) / ADEN3) + 3 * (1 - v) ^ 2 * v * (schur3Q1.eval (x / 288) (t / 288) / ADEN3) + 3 * (1 - v) * v ^ 2 * (schur3Q2.eval (x / 288) (t / 288) / ADEN3) + v ^ 3 * (schur3Q3.eval (x / 288) (t / 288) / ADEN3) := by ring
          rw [hdiv]
          have hw0 : 0 ≤ (1 - v) ^ 3 := by positivity
          have hw1 : 0 ≤ 3 * (1 - v) ^ 2 * v := by positivity
          have hw2 : 0 ≤ 3 * (1 - v) * v ^ 2 := by positivity
          have hw3 : 0 ≤ v ^ 3 := by positivity
          nlinarith
        · push Not at hhalf
          rw [schur3_bern_r1 x t s]
          set v : ℝ := 2 * s ^ 2 - 1
          have hv0 : 0 ≤ v := by dsimp [v]; linarith
          have hv1 : v ≤ 1 := by dsimp [v]; linarith
          have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv1
          have hq4 := schur3Q_le_Phi schur3Q4 schur3Q4_ok hx_bd ht_bd hxt
          have hq5 := schur3Q_le_Phi schur3Q5 schur3Q5_ok hx_bd ht_bd hxt
          have hq6 := schur3Q_le_Phi schur3Q6 schur3Q6_ok hx_bd ht_bd hxt
          have hq7 := schur3Q_le_Phi schur3Q7 schur3Q7_ok hx_bd ht_bd hxt
          have hsumw : (1 - v) ^ 3 + 3 * (1 - v) ^ 2 * v + 3 * (1 - v) * v ^ 2 + v ^ 3 = 1 := by ring
          have hdiv : ((1 - v) ^ 3 * schur3Q4.eval (x / 288) (t / 288) + 3 * (1 - v) ^ 2 * v * schur3Q5.eval (x / 288) (t / 288) + 3 * (1 - v) * v ^ 2 * schur3Q6.eval (x / 288) (t / 288) + v ^ 3 * schur3Q7.eval (x / 288) (t / 288)) / (ADEN3 : ℝ) =
              (1 - v) ^ 3 * (schur3Q4.eval (x / 288) (t / 288) / ADEN3) + 3 * (1 - v) ^ 2 * v * (schur3Q5.eval (x / 288) (t / 288) / ADEN3) + 3 * (1 - v) * v ^ 2 * (schur3Q6.eval (x / 288) (t / 288) / ADEN3) + v ^ 3 * (schur3Q7.eval (x / 288) (t / 288) / ADEN3) := by ring
          rw [hdiv]
          have hw0 : 0 ≤ (1 - v) ^ 3 := by positivity
          have hw1 : 0 ≤ 3 * (1 - v) ^ 2 * v := by positivity
          have hw2 : 0 ≤ 3 * (1 - v) * v ^ 2 := by positivity
          have hw3 : 0 ≤ v ^ 3 := by positivity
          nlinarith
    have hred : ∀ x y1 y2 : ℝ, x ≤ y2 → y2 ≤ y1 →
        (7169 / 10000 : ℝ) + schur3Poly x y1 y2 ≤ Real.exp (x + (3 / 10 : ℝ) * (y1 + y2)) + schur3Buf x y1 y2 ∧
        (7169 / 10000 : ℝ) + schur3Poly x y1 y2 ≤ Real.exp (y1 + (3 / 10 : ℝ) * (x + y2)) + schur3Buf x y1 y2 ∧
        (7169 / 10000 : ℝ) + schur3Poly x y1 y2 ≤ Real.exp (y2 + (3 / 10 : ℝ) * (x + y1)) + schur3Buf x y1 y2 := by
      intro x y1 y2 hxy2 hy21
      have hb := hsorted x y1 y2 hxy2 hy21
      have hphi_le : schur3Phi x ((y1 + y2) / 2) ≤ Real.exp (x + (3 / 10 : ℝ) * (y1 + y2)) + schur3Buf x y1 y2 := by
        dsimp [schur3Phi, schur3Buf]
        have h1 : x + (3 / 5 : ℝ) * ((y1 + y2) / 2) = x + (3 / 10 : ℝ) * (y1 + y2) := by ring
        have h2 : (69 / 50 : ℝ) * ((y1 + y2) / 2) = (69 / 100 : ℝ) * (y1 + y2) := by ring
        rw [h1, h2]
        have hp2 : 0 ≤ Real.exp (-(9 / 50 : ℝ) * y1) * (500 + Real.exp ((69 / 100 : ℝ) * (x + y2))) := by positivity
        have hp3 : 0 ≤ Real.exp (-(9 / 50 : ℝ) * y2) * (500 + Real.exp ((69 / 100 : ℝ) * (x + y1))) := by positivity
        linarith
      have he1 : Real.exp (x + (3 / 10 : ℝ) * (y1 + y2)) ≤ Real.exp (y1 + (3 / 10 : ℝ) * (x + y2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have he2 : Real.exp (x + (3 / 10 : ℝ) * (y1 + y2)) ≤ Real.exp (y2 + (3 / 10 : ℝ) * (x + y1)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact ⟨by linarith, by linarith, by linarith⟩
    intro z1 z2 z3
    rcases le_total z1 z2 with h12 | h21 <;> rcases le_total z2 z3 with h23 | h32 <;> rcases le_total z1 z3 with h13 | h31
    ·
      have h := hred z1 z3 z2 h12 h23
      rw [schur3Poly_symm_23 z1 z3 z2, schur3Buf_symm_23 z1 z3 z2] at h
      exact ⟨by simpa [add_comm] using h.1, by simpa [add_comm] using h.2.2, by simpa [add_comm] using h.2.1⟩
    ·
      have h := hred z1 z3 z2 h12 h23
      rw [schur3Poly_symm_23 z1 z3 z2, schur3Buf_symm_23 z1 z3 z2] at h
      exact ⟨by simpa [add_comm] using h.1, by simpa [add_comm] using h.2.2, by simpa [add_comm] using h.2.1⟩
    ·
      have h := hred z1 z2 z3 h13 h32
      exact ⟨h.1, h.2.1, h.2.2⟩
    ·
      have h := hred z3 z2 z1 h31 h12
      have hp : schur3Poly z3 z2 z1 = schur3Poly z1 z2 z3 :=
        (schur3Poly_symm_12 z3 z2 z1).trans ((schur3Poly_symm_23 z2 z3 z1).trans (schur3Poly_symm_12 z2 z1 z3))
      have hb : schur3Buf z3 z2 z1 = schur3Buf z1 z2 z3 := by dsimp [schur3Buf]; ring
      rw [hp, hb] at h
      exact ⟨by simpa [add_comm] using h.2.2, by simpa [add_comm] using h.2.1, by simpa [add_comm] using h.1⟩
    ·
      have h := hred z2 z3 z1 h21 h13
      have hp : schur3Poly z2 z3 z1 = schur3Poly z1 z2 z3 :=
        (schur3Poly_symm_23 z2 z3 z1).trans (schur3Poly_symm_12 z2 z1 z3)
      have hb : schur3Buf z2 z3 z1 = schur3Buf z1 z2 z3 := by dsimp [schur3Buf]; ring
      rw [hp, hb] at h
      exact ⟨by simpa [add_comm] using h.2.2, by simpa [add_comm] using h.1, by simpa [add_comm] using h.2.1⟩
    ·
      have h := hred z2 z1 z3 h23 h31
      rw [schur3Poly_symm_12 z2 z1 z3, schur3Buf_symm_12 z2 z1 z3] at h
      exact ⟨by simpa [add_comm] using h.2.1, by simpa [add_comm] using h.1, by simpa [add_comm] using h.2.2⟩
    ·
      have h := hred z3 z1 z2 h32 h21
      have hp : schur3Poly z3 z1 z2 = schur3Poly z1 z2 z3 :=
        (schur3Poly_symm_12 z3 z1 z2).trans (schur3Poly_symm_23 z1 z3 z2)
      have hb : schur3Buf z3 z1 z2 = schur3Buf z1 z2 z3 := by dsimp [schur3Buf]; ring
      rw [hp, hb] at h
      exact ⟨by simpa [add_comm] using h.2.1, by simpa [add_comm] using h.2.2, by simpa [add_comm] using h.1⟩
    ·
      have h := hred z3 z1 z2 h32 h21
      have hp : schur3Poly z3 z1 z2 = schur3Poly z1 z2 z3 :=
        (schur3Poly_symm_12 z3 z1 z2).trans (schur3Poly_symm_23 z1 z3 z2)
      have hb : schur3Buf z3 z1 z2 = schur3Buf z1 z2 z3 := by dsimp [schur3Buf]; ring
      rw [hp, hb] at h
      exact ⟨by simpa [add_comm] using h.2.1, by simpa [add_comm] using h.2.2, by simpa [add_comm] using h.1⟩

end ThreeColorDiagonalRamseyImpl
