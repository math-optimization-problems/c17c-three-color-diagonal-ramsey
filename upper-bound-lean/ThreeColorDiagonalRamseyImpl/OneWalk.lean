module

public import ThreeColorDiagonalRamseyImpl.Elementary

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import ThreeColorDiagonalRamseyImpl.MultiWalk


namespace ThreeColorDiagonalRamseyImpl


public inductive OneWalk {α : Type*} [DecidableEq α]
    (c : α → α → Fin 3) : Finset α → Finset α → ℕ → ℕ → ℕ → Finset α → Finset α → Prop
  | nil {X Y : Finset α} (hX : X.Nonempty) (hY : Y.Nonempty) :
      OneWalk c X Y 0 0 0 X Y
  | step0 {X Y X' Y' : Finset α} {h0 h1 h2 : ℕ} {v : α}
      (hv : v ∈ X)
      (hX1 : (colorNbhd c X 0 v).Nonempty)
      (hY1 : (colorNbhd c Y 0 v).Nonempty)
      (hrest : OneWalk c (colorNbhd c X 0 v) (colorNbhd c Y 0 v) h0 h1 h2 X' Y') :
      OneWalk c X Y (h0 + 1) h1 h2 X' Y'
  | step1 {X Y X' Y' : Finset α} {h0 h1 h2 : ℕ} {v : α}
      (hv : v ∈ X)
      (hX1 : (colorNbhd c X 1 v).Nonempty)
      (hrest : OneWalk c (colorNbhd c X 1 v) Y h0 h1 h2 X' Y') :
      OneWalk c X Y h0 (h1 + 1) h2 X' Y'
  | step2 {X Y X' Y' : Finset α} {h0 h1 h2 : ℕ} {v : α}
      (hv : v ∈ X)
      (hX1 : (colorNbhd c X 2 v).Nonempty)
      (hrest : OneWalk c (colorNbhd c X 2 v) Y h0 h1 h2 X' Y') :
      OneWalk c X Y h0 h1 (h2 + 1) X' Y'

private lemma OneWalk.avoids_aux {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} (hsym : ∀ u v, c u v = c v u)
    {X Y X' Y' : Finset α} {h0 h1 h2 : ℕ}
    (hw : OneWalk c X Y h0 h1 h2 X' Y') :
    ∀ (kX kY : Fin 3 → ℕ), X ⊆ Y → kX 0 = kY 0 → Avoids c X kX → Avoids c Y kY →
      X' ⊆ Y' ∧ X'.Nonempty ∧ Y'.Nonempty ∧ Y' ⊆ Y ∧
      h0 + 2 ≤ kY 0 ∧ h1 + 2 ≤ kX 1 ∧ h2 + 2 ≤ kX 2 ∧
      Avoids c Y' ![kY 0 - h0, kY 1, kY 2] := by
  induction hw with
  | nil hX hY =>
    intro kX kY hXY _ hAX hAY
    have hk0 := avoids_ge_two hAY hY 0
    have hk1 := avoids_ge_two hAX hX 1
    have hk2 := avoids_ge_two hAX hX 2
    refine ⟨hXY, hX, hY, Finset.Subset.refl _, by omega, by omega, by omega, ?_⟩
    intro col S hS hcard
    have hkeq : (![kY 0 - 0, kY 1, kY 2] : Fin 3 → ℕ) col = kY col := by fin_cases col <;> simp
    rw [hkeq] at hcard; exact hAY col S hS hcard
  | @step0 X Y X' Y' h0 h1 h2 v hv hX1 hY1 _ ih =>
    intro kX kY hXY hk0eq hAX hAY
    have hsub : colorNbhd c X 0 v ⊆ colorNbhd c Y 0 v := Finset.filter_subset_filter _ hXY
    have hAX' := avoids_colorNbhd hsym hAX hv 0
    have hAY' := avoids_colorNbhd hsym hAY (hXY hv) 0
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := ih _ _ hsub (by simp [hk0eq]) hAX' hAY'
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)] at r5 r6 r7 r8
    refine ⟨r1, r2, r3, r4.trans (Finset.filter_subset _ _), by omega, r6, r7, ?_⟩
    intro col S hS hcard
    have hkeq : (![kY 0 - (h0 + 1), kY 1, kY 2] : Fin 3 → ℕ) col = (![kY 0 - 1 - h0, kY 1, kY 2] : Fin 3 → ℕ) col := by
      fin_cases col
      · simp; omega
      · simp
      · simp
    rw [hkeq] at hcard; exact r8 col S hS hcard
  | @step1 X Y X' Y' h0 h1 h2 v hv hX1 _ ih =>
    intro kX kY hXY hk0eq hAX hAY
    have hsub : colorNbhd c X 1 v ⊆ Y := (Finset.filter_subset _ _).trans hXY
    have hAX' := avoids_colorNbhd hsym hAX hv 1
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := ih _ _ hsub (by simp [hk0eq]) hAX' hAY
    simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)] at r6 r7
    exact ⟨r1, r2, r3, r4, r5, by omega, r7, r8⟩
  | @step2 X Y X' Y' h0 h1 h2 v hv hX1 _ ih =>
    intro kX kY hXY hk0eq hAX hAY
    have hsub : colorNbhd c X 2 v ⊆ Y := (Finset.filter_subset _ _).trans hXY
    have hAX' := avoids_colorNbhd hsym hAX hv 2
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := ih _ _ hsub (by simp [hk0eq]) hAX' hAY
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] at r6 r7
    exact ⟨r1, r2, r3, r4, r5, r6, by omega, r8⟩

public theorem OneWalk.avoids_terminal {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} (hsym : ∀ u v, c u v = c v u)
    {X Y X' Y' : Finset α} {h0 h1 h2 : ℕ}
    (hw : OneWalk c X Y h0 h1 h2 X' Y')
    {k : Fin 3 → ℕ} (hXY : X ⊆ Y) (hA : Avoids c Y k) :
    X' ⊆ Y' ∧ X'.Nonempty ∧ Y'.Nonempty ∧ Y' ⊆ Y ∧
    h0 + 2 ≤ k 0 ∧ h1 + 1 ≤ k 1 ∧ h2 + 1 ≤ k 2 ∧
    Avoids c Y' ![k 0 - h0, k 1, k 2] := by
  have hAX : Avoids c X k := fun col S hS hcard => hA col S (hS.trans hXY) hcard
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hw.avoids_aux hsym k k hXY rfl hAX hA
  exact ⟨r1, r2, r3, r4, r5, by omega, by omega, r8⟩


private lemma hasDerivAt_posPart_rpow {τ : ℝ} (hτ : 1 < τ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ τ) (if 0 < x then τ * x ^ (τ - 1) else 0) x := by
  by_cases hpos : 0 < x
  · simp only [hpos, ↓reduceIte]
    have hev : (fun t : ℝ => (max 0 t) ^ τ) =ᶠ[nhds x] (fun t : ℝ => t ^ τ) := by
      filter_upwards [eventually_gt_nhds hpos] with t ht
      rw [max_eq_right (le_of_lt ht)]
    have hd := (hasDerivAt_id x).rpow_const (p := τ) (Or.inl (ne_of_gt hpos))
    simpa [mul_comm] using hd.congr_of_eventuallyEq hev
  · simp only [hpos, ↓reduceIte]
    rcases lt_or_eq_of_le (not_lt.mp hpos) with hneg | rfl
    · have hev : (fun t : ℝ => (max 0 t) ^ τ) =ᶠ[nhds x] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [eventually_lt_nhds hneg] with t ht
        rw [max_eq_left (le_of_lt ht), Real.zero_rpow (by linarith)]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    ·
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : (max (0 : ℝ) 0) ^ τ = 0 := by rw [max_self, Real.zero_rpow (by linarith)]
      simp only [h0, sub_zero, zero_add, smul_eq_mul]
      refine squeeze_zero_norm' ?_ (by
        have hc : ContinuousAt (fun t : ℝ => |t| ^ (τ - 1)) 0 :=
          (Real.continuous_rpow_const (by linarith : 0 ≤ τ - 1)).continuousAt.comp continuous_abs.continuousAt
        simpa [Real.zero_rpow (by linarith : τ - 1 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases htpos : 0 < t
      · rw [max_eq_right (le_of_lt htpos), abs_of_pos (Real.rpow_pos_of_pos htpos τ), abs_of_pos htpos]
        have : t⁻¹ * t ^ τ = t ^ (τ - 1) := by
          rw [Real.rpow_sub htpos, Real.rpow_one, div_eq_inv_mul]
        linarith
      · rw [max_eq_left (not_lt.mp htpos), Real.zero_rpow (by linarith), abs_zero, mul_zero]
        exact Real.rpow_nonneg (abs_nonneg t) _

private lemma convexOn_posPart_rpow {τ : ℝ} (hτ : 1 < τ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => (max 0 t) ^ τ) := by
  let f : ℝ → ℝ := fun t => (max 0 t) ^ τ
  let f' : ℝ → ℝ := fun t => if 0 < t then τ * t ^ (τ - 1) else 0
  have hd : ∀ x, HasDerivAt f (f' x) x := fun x => hasDerivAt_posPart_rpow hτ x
  have hf'_mono : Monotone f' := by
    intro x y hxy
    dsimp [f']
    split_ifs with hx hy hy
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hx) hxy (by linarith)) (by linarith)
    · exfalso; linarith
    · positivity
    · exact le_rfl
  have htan : ∀ x y : ℝ, f x + f' x * (y - x) ≤ f y := by
    intro x y
    let g : ℝ → ℝ := fun t => f t - f x - f' x * (t - x)
    have hdg : ∀ t, HasDerivAt g (f' t - f' x) t := fun t => by
      have h := ((hd t).sub (hasDerivAt_const t (f x))).sub (((hasDerivAt_id t).sub (hasDerivAt_const t x)).const_mul (f' x))
      convert h using 1
      · funext s; rfl
      · ring
    have hg0 : g x = 0 := by dsimp [g]; ring
    have hg_nn : 0 ≤ g y := by
      rcases le_total x y with hxy | hyx
      · have hm : MonotoneOn g (Set.Ici x) :=
          monotoneOn_of_deriv_nonneg (convex_Ici x)
            (fun t _ => (hdg t).continuousAt.continuousWithinAt)
            (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
            (fun t ht => by rw [(hdg t).deriv]; exact sub_nonneg.mpr (hf'_mono (interior_subset ht)))
        simpa [hg0] using hm (le_rfl : x ∈ Set.Ici x) hxy hxy
      · have ha : AntitoneOn g (Set.Iic x) :=
          antitoneOn_of_deriv_nonpos (convex_Iic x)
            (fun t _ => (hdg t).continuousAt.continuousWithinAt)
            (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
            (fun t ht => by rw [(hdg t).deriv]; exact sub_nonpos.mpr (hf'_mono (interior_subset ht)))
        simpa [hg0] using ha hyx (le_rfl : x ∈ Set.Iic x) hyx
    dsimp [g] at hg_nn; linarith
  refine ⟨convex_univ, fun a _ b _ t1 t2 ht1 ht2 ht12 => ?_⟩
  set m := t1 * a + t2 * b
  have ha := htan m a
  have hb := htan m b
  have hcomb : t1 * (a - m) + t2 * (b - m) = 0 := by
    have h1 : t1 * (a - m) + t2 * (b - m) = (1 - (t1 + t2)) * m := by dsimp [m]; ring
    rw [ht12] at h1; linarith
  calc f m = (t1 + t2) * f m + f' m * (t1 * (a - m) + t2 * (b - m)) := by rw [ht12, hcomb]; ring
    _ = t1 * (f m + f' m * (a - m)) + t2 * (f m + f' m * (b - m)) := by ring
    _ ≤ t1 * f a + t2 * f b := by nlinarith

private lemma log_one_add_bounds {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x - 2 * x ^ 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  have hx1 : -1 / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hpos : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hlo : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have h1 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [ne_of_gt hpos]; ring
    have h2 : x - 2 * x ^ 2 ≤ x / (1 + x) := by
      rw [le_div_iff₀ hpos]
      have : x - (x - 2 * x ^ 2) * (1 + x) = x ^ 2 * (1 + 2 * x) := by ring
      have hnn : 0 ≤ x ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
      linarith
    linarith
  exact ⟨hlo, hup⟩


private lemma log_tilt_ge {p z A : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hz0 : 0 < z) (hz1 : z < 1) :
    z * A - divK p z ≤ Real.log (p * Real.exp A + (1 - p) * Real.exp (-p * A / (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  set q : ℝ := p + (1 - p) * z
  have hq0 : 0 < q := by dsimp [q]; nlinarith
  have h1q : 1 - q = (1 - p) * (1 - z) := by dsimp [q]; ring
  have h1q0 : 0 < 1 - q := by rw [h1q]; positivity
  set u1 : ℝ := (p / q) * Real.exp A
  set u2 : ℝ := ((1 - p) / (1 - q)) * Real.exp (-p * A / (1 - p))
  have hu1 : 0 < u1 := by dsimp [u1]; positivity
  have hu2 : 0 < u2 := by dsimp [u2]; positivity
  have hcomb : q * u1 + (1 - q) * u2 = p * Real.exp A + (1 - p) * Real.exp (-p * A / (1 - p)) := by
    dsimp [u1, u2]; field_simp [ne_of_gt hq0, ne_of_gt h1q0]
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hu1 hu2 (le_of_lt hq0) (le_of_lt h1q0) (by ring)
  simp only [smul_eq_mul] at hconc
  rw [hcomb] at hconc
  have hl1 : Real.log u1 = A - Real.log (q / p) := by
    dsimp [u1]
    rw [Real.log_mul (ne_of_gt (div_pos hp0 hq0)) (ne_of_gt (Real.exp_pos A)), Real.log_exp,
      Real.log_div (ne_of_gt hp0) (ne_of_gt hq0), Real.log_div (ne_of_gt hq0) (ne_of_gt hp0)]
    ring
  have hl2 : Real.log u2 = -p * A / (1 - p) - Real.log (1 - z) := by
    dsimp [u2]
    have hrat : (1 - p) / (1 - q) = (1 - z)⁻¹ := by rw [h1q]; field_simp [ne_of_gt h1p, ne_of_gt h1z]
    rw [hrat, Real.log_mul (ne_of_gt (inv_pos.mpr h1z)) (ne_of_gt (Real.exp_pos _)), Real.log_exp, Real.log_inv]
    ring
  have hdiv : divK p z = q * Real.log (q / p) + (1 - q) * Real.log (1 - z) := by
    rw [divK_def, ite_eq_right (fun h => absurd h (ne_of_lt hp1)), h1q]
    have harg : 1 - z + z / p = q / p := by dsimp [q]; field_simp [ne_of_gt hp0]; ring
    rw [harg]
  have hcoeff : q * A + (1 - q) * (-p * A / (1 - p)) = z * A := by
    rw [h1q]; dsimp [q]; field_simp [ne_of_gt h1p]; ring
  rw [hl1, hl2] at hconc
  linarith

private lemma aux_g_ge {y z u : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    let L0 := -Real.log (1 - y) + y * (1 - z) / z
    Real.log y + (1 - z) * (1 - y) ≤ Real.log u + z * ((1 - u) / u) * (L0 + Real.log (1 - u)) := by
  intro L0
  let N : ℝ → ℝ := fun t => (1 - z) * t - z * (L0 + Real.log (1 - t))
  let g : ℝ → ℝ := fun t => Real.log t + z * ((1 - t) / t) * (L0 + Real.log (1 - t))
  have hNy : N y = 0 := by dsimp [N, L0]; field_simp [ne_of_gt hz0]; ring
  have hdN : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt N ((1 - z) + z / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
    have hdlog : HasDerivAt (fun x => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1t
      convert h using 1
      · funext s; rfl
      · simp; ring
    have h := ((hasDerivAt_id t).const_mul (1 - z)).sub (((hasDerivAt_const t L0).add hdlog).const_mul z)
    have hfun : N = (fun y : ℝ => (1 - z) * id y) - fun y : ℝ => z * (((fun _ : ℝ => L0) + (fun x : ℝ => Real.log (1 - x)) : ℝ → ℝ) y) := by
      funext s; simp only [N, Pi.sub_apply, Pi.add_apply, id_eq]
    have hder : 1 - z + z / (1 - t) = (1 - z) * 1 - z * (0 + -(1 - t)⁻¹) := by field_simp [h1t]; ring
    rw [hfun, hder]; exact h
  have hNmono : StrictMonoOn N (Set.Ioo (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun t ht => (hdN t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioo] at ht; rw [(hdN t ht).deriv]
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have h1z : 0 < 1 - z := sub_pos.mpr hz1
        positivity)
  have hdg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (N t / t ^ 2) t := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt ht.1
    have h1t : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
    have hdt1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log htne
    have hdt2 : HasDerivAt (fun x => (1 - x) / x) (-(1 / t ^ 2)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div (hasDerivAt_id t) htne
      convert h using 1
      · funext s; rfl
      · simp; ring
    have hdt3 : HasDerivAt (fun x => L0 + Real.log (1 - x)) (-(1 - t)⁻¹) t := by
      have h := (hasDerivAt_const t L0).add (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1t)
      convert h using 1
      · funext s; rfl
      · simp; ring
    have hsum := hdt1.add ((hdt2.const_mul z).mul hdt3)
    have hfun : g = Real.log + (fun y => z * ((1 - y) / y)) * fun x => L0 + Real.log (1 - x) := by
      funext s; simp only [g, Pi.add_apply, Pi.mul_apply]
    have hder : N t / t ^ 2 = t⁻¹ + (z * -(1 / t ^ 2) * (L0 + Real.log (1 - t)) + z * ((1 - t) / t) * -(1 - t)⁻¹) := by
      dsimp [N]; field_simp [htne, h1t]; ring
    rw [hfun, hder]; exact hsum
  have hgy : g y = Real.log y + (1 - z) * (1 - y) := by
    dsimp [g, L0]; field_simp [ne_of_gt hy0, ne_of_gt hz0]; ring
  rw [← hgy]
  rcases le_total y u with hyu | huy
  · have hmono : MonotoneOn g (Set.Icc y u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc y u)
        (fun t ht => (hdg t ⟨lt_of_lt_of_le hy0 ht.1, lt_of_le_of_lt ht.2 hu1⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hdg t ⟨lt_of_lt_of_le hy0 (interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 hu1⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hy0 ht.1, lt_trans ht.2 hu1⟩
          rw [(hdg t ht_oo).deriv]
          exact div_nonneg (by rw [← hNy]; exact le_of_lt (hNmono ⟨hy0, hy1⟩ ht_oo ht.1)) (sq_nonneg t))
    exact hmono (Set.left_mem_Icc.mpr hyu) (Set.right_mem_Icc.mpr hyu) hyu
  · have hanti : AntitoneOn g (Set.Icc u y) :=
      antitoneOn_of_deriv_nonpos (convex_Icc u y)
        (fun t ht => (hdg t ⟨lt_of_lt_of_le hu0 ht.1, lt_of_le_of_lt ht.2 hy1⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hdg t ⟨lt_of_lt_of_le hu0 (interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 hy1⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hu0 ht.1, lt_trans ht.2 hy1⟩
          rw [(hdg t ht_oo).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (by rw [← hNy]; exact le_of_lt (hNmono ht_oo ⟨hy0, hy1⟩ ht.2)) (sq_nonneg t))
    exact hanti (Set.left_mem_Icc.mpr huy) (Set.right_mem_Icc.mpr huy) huy

private lemma scalar_o3 {p y z J a μ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hJ0 : 0 < J) (hμ0 : 0 < μ)
    (ho1a : -Real.log (1 - y) + y * (1 - z) / z < J * (a + Real.log p))
    (ho1b : μ < Real.exp (-(-Real.log y - (1 - z) * (1 - y) + J * divK p z))) :
    μ < 1 ∧
    ∀ u : ℝ, 0 < u → u ≤ μ →
      let w := 1 / J
      let Ap := ((1 - u) / u) * (a + w * Real.log (1 - u) + Real.log p)
      0 < Ap ∧ (μ / u) ^ w < p * Real.exp Ap + (1 - p) * Real.exp (-p * Ap / (1 - p)) := by
  have hBpos : 0 < -Real.log y - (1 - z) * (1 - y) + J * divK p z := by
    have hle := Real.log_le_sub_one_of_pos hy0
    have hdk := divK_nonneg hp0 (le_of_lt hp1) (by nlinarith) (le_of_lt hz1)
    nlinarith
  have hμ1 : μ < 1 := lt_trans ho1b (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨hμ1, fun u hu0 huμ => ?_⟩
  intro w Ap
  have hu1 : u < 1 := lt_of_le_of_lt huμ hμ1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hstep1 : Real.log μ < Real.log u + J * (z * Ap - divK p z) := by
    have hlogμ : Real.log μ < Real.log y + (1 - z) * (1 - y) - J * divK p z := by
      have h := Real.log_lt_log hμ0 ho1b; rw [Real.log_exp] at h; linarith
    have hg := aux_g_ge hy0 hy1 hz0 hz1 hu0 hu1
    have hJAp : J * Ap = ((1 - u) / u) * (J * (a + Real.log p) + Real.log (1 - u)) := by
      dsimp [Ap, w]; field_simp [ne_of_gt hJ0]; ring
    have hmono : z * ((1 - u) / u) * (-Real.log (1 - y) + y * (1 - z) / z + Real.log (1 - u)) <
        z * (J * Ap) := by
      rw [hJAp, ← mul_assoc]
      exact mul_lt_mul_of_pos_left (by linarith only [ho1a]) (by positivity)
    linarith only [hlogμ, hg, hmono]
  have hpow : (μ / u) ^ w < Real.exp (z * Ap - divK p z) := by
    rw [Real.rpow_def_of_pos (div_pos hμ0 hu0), Real.log_div (ne_of_gt hμ0) (ne_of_gt hu0)]
    apply Real.exp_lt_exp.mpr; dsimp [w]; rw [mul_one_div, div_lt_iff₀ hJ0]; linarith only [hstep1]
  have hlt : (μ / u) ^ w < p * Real.exp Ap + (1 - p) * Real.exp (-p * Ap / (1 - p)) := by
    have hltg := log_tilt_ge hp0 hp1 hz0 hz1 (A := Ap)
    have hpos_rhs : 0 < p * Real.exp Ap + (1 - p) * Real.exp (-p * Ap / (1 - p)) := by
      have h1p : 0 < 1 - p := sub_pos.mpr hp1; positivity
    have hexp := Real.exp_le_exp.mpr hltg
    rw [Real.exp_log hpos_rhs] at hexp
    exact lt_of_lt_of_le hpow hexp
  have hAp_pos : 0 < Ap := by
    by_contra hle; push Not at hle
    have ha_pos : 0 < a + Real.log p := by
      have h1 : 0 < -Real.log (1 - y) := by have := Real.log_neg (sub_pos.mpr hy1) (by linarith); linarith
      have h2 : 0 < y * (1 - z) / z := by positivity
      nlinarith
    have hu_nonpos : a + w * Real.log (1 - u) + Real.log p ≤ 0 := by
      have hpos : 0 < (1 - u) / u := div_pos h1u hu0; dsimp [Ap] at hle; nlinarith
    set uStar : ℝ := 1 - Real.exp (-J * (a + Real.log p))
    have huStar0 : 0 < uStar := by
      dsimp [uStar]; linarith [Real.exp_lt_one_iff.mpr (show -J * (a + Real.log p) < 0 by nlinarith)]
    have huStar_le : uStar ≤ u := by
      dsimp [uStar]
      have hlog : Real.log (1 - u) ≤ -J * (a + Real.log p) := by
        dsimp [w] at hu_nonpos
        have hmul := mul_le_mul_of_nonneg_left hu_nonpos (le_of_lt hJ0)
        rw [mul_add, mul_add, ← mul_assoc, mul_one_div_cancel (ne_of_gt hJ0), one_mul, mul_zero] at hmul
        linarith
      have hexp := Real.exp_le_exp.mpr hlog; rw [Real.exp_log h1u] at hexp; linarith
    have hAp_zero : ((1 - uStar) / uStar) * (a + w * Real.log (1 - uStar) + Real.log p) = 0 := by
      have h1s : 1 - uStar = Real.exp (-J * (a + Real.log p)) := by dsimp [uStar]; ring
      rw [h1s, Real.log_exp]; dsimp [w]; field_simp [ne_of_gt hJ0]; ring
    have huStar_μ : uStar ≤ μ := le_trans huStar_le huμ
    have huStar_1 : uStar < 1 := lt_of_le_of_lt huStar_μ hμ1
    have hlogμ : Real.log μ < Real.log y + (1 - z) * (1 - y) - J * divK p z := by
      have h := Real.log_lt_log hμ0 ho1b; rw [Real.log_exp] at h; linarith
    have hg := aux_g_ge hy0 hy1 hz0 hz1 huStar0 huStar_1
    have hJAp0 : J * (((1 - uStar) / uStar) * (a + w * Real.log (1 - uStar) + Real.log p)) =
        ((1 - uStar) / uStar) * (J * (a + Real.log p) + Real.log (1 - uStar)) := by
      dsimp [w]; field_simp [ne_of_gt hJ0]; ring
    have hstep_s : Real.log μ < Real.log uStar - J * divK p z := by
      have hpos : 0 < z * ((1 - uStar) / uStar) := by positivity
      have hm : z * ((1 - uStar) / uStar) * (-Real.log (1 - y) + y * (1 - z) / z + Real.log (1 - uStar)) < 0 := by
        have hlt1 := mul_lt_mul_of_pos_left (show -Real.log (1 - y) + y * (1 - z) / z + Real.log (1 - uStar) <
            J * (a + Real.log p) + Real.log (1 - uStar) by linarith only [ho1a]) hpos
        have hzero : ((1 - uStar) / uStar) * (J * (a + Real.log p) + Real.log (1 - uStar)) = 0 := by
          rw [← hJAp0, hAp_zero, mul_zero]
        have hrz : z * ((1 - uStar) / uStar) * (J * (a + Real.log p) + Real.log (1 - uStar)) = 0 := by
          rw [mul_assoc, hzero, mul_zero]
        linarith only [hlt1, hrz]
      linarith
    have hdk := divK_nonneg hp0 (le_of_lt hp1) (by nlinarith) (le_of_lt hz1)
    have hlu : Real.log uStar ≤ Real.log μ := Real.log_le_log huStar0 huStar_μ
    nlinarith
  exact ⟨hAp_pos, hlt⟩


section ScoreFunctional

variable {N : ℕ} (c : Fin N → Fin N → Fin 3) (p τ q : ℝ)

private noncomputable def rowExc (Y : Finset (Fin N)) (ν : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Y, ν j * ((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p)

private noncomputable def rowSum (X Y : Finset (Fin N)) (ν : Fin N → ℝ) : ℝ :=
  ∑ i ∈ X, (max 0 (rowExc c p Y ν i)) ^ τ

private noncomputable def colPowQ (Y : Finset (Fin N)) (ν : Fin N → ℝ) : ℝ :=
  ∑ j ∈ Y, (ν j) ^ q

private noncomputable def scoreObj (X Y : Finset (Fin N)) (ν : Fin N → ℝ) : ℝ :=
  rowSum c p τ X Y ν * (colPowQ q Y ν) ^ (-τ / q)

private def simpY (Y : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {ν | (∀ j ∈ Y, 0 ≤ ν j) ∧ (∀ j ∉ Y, ν j = 0) ∧ ∑ j ∈ Y, ν j = 1}

private lemma simpY_nonempty {Y : Finset (Fin N)} (hY : Y.Nonempty) : (simpY Y).Nonempty := by
  refine ⟨fun j => if j ∈ Y then (Y.card : ℝ)⁻¹ else 0, ?_, ?_, ?_⟩
  · intro j hj; dsimp only; simp only [hj, ↓reduceIte]; positivity
  · intro j hj; dsimp only; simp only [hj, ↓reduceIte]
  · have hsum : ∑ j ∈ Y, (if j ∈ Y then (Y.card : ℝ)⁻¹ else 0) = ∑ _j ∈ Y, (Y.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hY.card_pos.ne')

private lemma simpY_isCompact (Y : Finset (Fin N)) : IsCompact (simpY Y) := by
  have hsub : simpY Y ⊆ Set.pi Set.univ fun _ : Fin N => Set.Icc (0 : ℝ) 1 := by
    intro ν hν j _
    by_cases hj : j ∈ Y
    · refine ⟨hν.1 j hj, ?_⟩
      calc ν j ≤ ∑ k ∈ Y, ν k := Finset.single_le_sum (fun k hk => hν.1 k hk) hj
        _ = 1 := hν.2.2
    · rw [hν.2.1 j hj]; exact ⟨le_rfl, zero_le_one⟩
  have hclosed : IsClosed (simpY Y) := by
    have h1 : IsClosed {ν : Fin N → ℝ | ∀ j ∈ Y, 0 ≤ ν j} := by
      have heq : {ν : Fin N → ℝ | ∀ j ∈ Y, 0 ≤ ν j} = ⋂ j ∈ Y, {ν : Fin N → ℝ | 0 ≤ ν j} := by ext ν; simp
      rw [heq]; exact isClosed_biInter fun j _ => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {ν : Fin N → ℝ | ∀ j ∉ Y, ν j = 0} := by
      have heq : {ν : Fin N → ℝ | ∀ j ∉ Y, ν j = 0} = ⋂ j ∈ ({j : Fin N | j ∉ Y} : Set (Fin N)), {ν : Fin N → ℝ | ν j = 0} := by ext ν; simp
      rw [heq]; exact isClosed_biInter fun j _ => isClosed_eq (continuous_apply j) continuous_const
    have h3 : IsClosed {ν : Fin N → ℝ | ∑ j ∈ Y, ν j = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma colPowQ_pos_and_bound {m : ℕ} (hm : 2 ≤ m) {Y : Finset (Fin N)}
    (hY : Y.Nonempty) {ν : Fin N → ℝ} (hν : ν ∈ simpY Y) :
    let qm : ℝ := (m : ℝ) / ((m : ℝ) - 1)
    0 < colPowQ qm Y ν ∧ (Y.card : ℝ) ^ (-(1 / (m : ℝ))) ≤ (colPowQ qm Y ν) ^ (1 / qm) := by
  intro qm
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hqm1 : 1 < qm := by
    dsimp [qm]; rw [one_lt_div (by linarith)]; linarith
  have hconj : Real.HolderConjugate qm (m : ℝ) := by
    refine Real.holderConjugate_iff.mpr ⟨hqm1, ?_⟩
    dsimp [qm]; field_simp [ne_of_gt (by linarith : (0 : ℝ) < (m : ℝ)), ne_of_gt (by linarith : (0 : ℝ) < (m : ℝ) - 1)]; ring
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Y) hconj
    (fun j hj => hν.1 j hj) (fun _ _ => zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, hν.2.2] at hhold
  have hcard : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hcp_pos : 0 < colPowQ qm Y ν := by
    have hnonneg : 0 ≤ colPowQ qm Y ν := Finset.sum_nonneg fun j hj => Real.rpow_nonneg (hν.1 j hj) _
    by_contra hle
    have h0 : colPowQ qm Y ν = 0 := le_antisymm (not_lt.mp hle) hnonneg
    dsimp [colPowQ] at h0
    rw [h0, Real.zero_rpow (by positivity), zero_mul] at hhold
    linarith
  refine ⟨hcp_pos, ?_⟩
  rw [Real.rpow_neg (le_of_lt hcard), inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hcard _)]
  exact hhold

private lemma scoreObj_continuousOn {m : ℕ} (hm : 2 ≤ m) (hτ : 1 < τ) {X Y : Finset (Fin N)}
    (hY : Y.Nonempty) :
    ContinuousOn (scoreObj c p τ ((m : ℝ) / ((m : ℝ) - 1)) X Y) (simpY Y) := by
  set qm : ℝ := (m : ℝ) / ((m : ℝ) - 1)
  have hqm_pos : 0 < qm := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    dsimp [qm]; positivity
  have hrow : Continuous (rowSum c p τ X Y) := by
    unfold rowSum rowExc
    have hτ0 : 0 ≤ τ := by linarith
    fun_prop
  have hcol : ContinuousOn (fun ν : Fin N → ℝ => (colPowQ qm Y ν) ^ (-τ / qm)) (simpY Y) := by
    have hc : Continuous (colPowQ qm Y) := by
      unfold colPowQ
      have hqm_nn : 0 ≤ qm := le_of_lt hqm_pos
      fun_prop
    intro ν hν
    have hpos := (colPowQ_pos_and_bound hm hY hν).1
    exact ((Real.continuousAt_rpow_const (colPowQ qm Y ν) (-τ / qm) (Or.inl (ne_of_gt hpos))).comp
      hc.continuousAt).continuousWithinAt
  exact hrow.continuousOn.mul hcol

private lemma scoreObj_smul {X Y : Finset (Fin N)} {ν : Fin N → ℝ} {s : ℝ}
    (hs : 0 < s) (hq0 : 0 < q) (_hτ0 : 0 < τ) (hν : ∀ j ∈ Y, 0 ≤ ν j) :
    scoreObj c p τ q X Y (fun j => s * ν j) = scoreObj c p τ q X Y ν := by
  have hrow : rowSum c p τ X Y (fun j => s * ν j) = s ^ τ * rowSum c p τ X Y ν := by
    dsimp [rowSum, rowExc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlin : ∑ j ∈ Y, (s * ν j) * ((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) =
        s * ∑ j ∈ Y, ν j * ((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hmax : max (0 : ℝ) (s * ∑ j ∈ Y, ν j * ((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p)) =
        s * max (0 : ℝ) (∑ j ∈ Y, ν j * ((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p)) := by
      rw [mul_max_of_nonneg _ _ (le_of_lt hs), mul_zero]
    rw [hlin, hmax, Real.mul_rpow (le_of_lt hs) (le_max_left _ _)]
  have hcol : colPowQ q Y (fun j => s * ν j) = s ^ q * colPowQ q Y ν := by
    dsimp [colPowQ]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => Real.mul_rpow (le_of_lt hs) (hν j hj)
  have hcp_nn : 0 ≤ colPowQ q Y ν := Finset.sum_nonneg fun j hj => Real.rpow_nonneg (hν j hj) q
  dsimp [scoreObj]
  rw [hrow, hcol, Real.mul_rpow (Real.rpow_nonneg (le_of_lt hs) q) hcp_nn,
    ← Real.rpow_mul (le_of_lt hs)]
  have hexp : q * (-τ / q) = -τ := mul_div_cancel₀ _ (ne_of_gt hq0)
  rw [hexp]
  have hcancel : s ^ τ * s ^ (-τ) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  calc s ^ τ * rowSum c p τ X Y ν * (s ^ (-τ) * colPowQ q Y ν ^ (-τ / q))
      = (s ^ τ * s ^ (-τ)) * (rowSum c p τ X Y ν * colPowQ q Y ν ^ (-τ / q)) := by ring
    _ = rowSum c p τ X Y ν * colPowQ q Y ν ^ (-τ / q) := by rw [hcancel, one_mul]

private noncomputable def Psi {m : ℕ} (hm : 2 ≤ m) (hτ : 1 < τ) (X Y : Finset (Fin N)) : ℝ :=
  if h : X.Nonempty ∧ Y.Nonempty then
    scoreObj c p τ ((m : ℝ) / ((m : ℝ) - 1)) X Y
      (Classical.choose ((simpY_isCompact Y).exists_isMaxOn (simpY_nonempty h.2)
        (scoreObj_continuousOn c p τ hm hτ (X := X) h.2)))
  else 0

private lemma Psi_nonneg {m : ℕ} (hm : 2 ≤ m) (hτ : 1 < τ) (X Y : Finset (Fin N)) :
    0 ≤ Psi c p τ hm hτ X Y := by
  unfold Psi
  split_ifs with h
  · set ν := Classical.choose ((simpY_isCompact Y).exists_isMaxOn (simpY_nonempty h.2)
      (scoreObj_continuousOn c p τ hm hτ (X := X) h.2))
    have hν : ν ∈ simpY Y := (Classical.choose_spec ((simpY_isCompact Y).exists_isMaxOn
      (simpY_nonempty h.2) (scoreObj_continuousOn c p τ hm hτ (X := X) h.2))).1
    dsimp [scoreObj, rowSum]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (le_max_left _ _) _)
      (Real.rpow_nonneg (le_of_lt (colPowQ_pos_and_bound hm h.2 hν).1) _)
  · exact le_rfl

private lemma scoreObj_le_Psi {m : ℕ} (hm : 2 ≤ m) (hτ : 1 < τ) {X Y : Finset (Fin N)}
    (hX : X.Nonempty) (hY : Y.Nonempty) {ν : Fin N → ℝ}
    (hν_nn : ∀ j ∈ Y, 0 ≤ ν j) (hν_supp : ∀ j ∉ Y, ν j = 0) (hν_sum : 0 < ∑ j ∈ Y, ν j) :
    scoreObj c p τ ((m : ℝ) / ((m : ℝ) - 1)) X Y ν ≤ Psi c p τ hm hτ X Y := by
  set S := ∑ j ∈ Y, ν j
  set qm : ℝ := (m : ℝ) / ((m : ℝ) - 1)
  have hqm_pos : 0 < qm := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    dsimp [qm]; positivity
  set ν1 : Fin N → ℝ := fun j => S⁻¹ * ν j
  have hν1_mem : ν1 ∈ simpY Y := by
    refine ⟨fun j hj => mul_nonneg (inv_nonneg.mpr (le_of_lt hν_sum)) (hν_nn j hj),
      fun j hj => by dsimp [ν1]; rw [hν_supp j hj, mul_zero], ?_⟩
    dsimp [ν1]; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (ne_of_gt hν_sum)
  have hsm := scoreObj_smul c p τ qm (X := X) (inv_pos.mpr hν_sum) hqm_pos (by linarith) hν_nn
  rw [← hsm]
  unfold Psi
  rw [dite_eq_left ⟨hX, hY⟩]
  exact (Classical.choose_spec ((simpY_isCompact Y).exists_isMaxOn (simpY_nonempty hY)
    (scoreObj_continuousOn c p τ hm hτ (X := X) hY))).2 hν1_mem

private lemma Psi_union_le {m : ℕ} (hm : 2 ≤ m) (hτ : 1 < τ) (X1 X2 Y : Finset (Fin N)) :
    Psi c p τ hm hτ (X1 ∪ X2) Y ≤ Psi c p τ hm hτ X1 Y + Psi c p τ hm hτ X2 Y := by
  by_cases hY : Y.Nonempty
  · by_cases hU : (X1 ∪ X2).Nonempty
    · have hPsiU : Psi c p τ hm hτ (X1 ∪ X2) Y =
          scoreObj c p τ ((m : ℝ) / ((m : ℝ) - 1)) (X1 ∪ X2) Y
            (Classical.choose ((simpY_isCompact Y).exists_isMaxOn (simpY_nonempty hY)
              (scoreObj_continuousOn c p τ hm hτ (X := X1 ∪ X2) hY))) := by
        unfold Psi; simp only [hU, hY, and_self, ↓reduceDIte]
      rw [hPsiU]
      set ν := Classical.choose ((simpY_isCompact Y).exists_isMaxOn (simpY_nonempty hY)
        (scoreObj_continuousOn c p τ hm hτ (X := X1 ∪ X2) hY))
      have hν : ν ∈ simpY Y := (Classical.choose_spec ((simpY_isCompact Y).exists_isMaxOn
        (simpY_nonempty hY) (scoreObj_continuousOn c p τ hm hτ (X := X1 ∪ X2) hY))).1
      set qm : ℝ := (m : ℝ) / ((m : ℝ) - 1)
      have hcol_nn : 0 ≤ (colPowQ qm Y ν) ^ (-τ / qm) :=
        Real.rpow_nonneg (le_of_lt (colPowQ_pos_and_bound hm hY hν).1) _
      have hrow_le : rowSum c p τ (X1 ∪ X2) Y ν ≤ rowSum c p τ X1 Y ν + rowSum c p τ X2 Y ν := by
        dsimp [rowSum]
        have h := Finset.sum_union_inter (s₁ := X1) (s₂ := X2) (f := fun i => (max 0 (rowExc c p Y ν i)) ^ τ)
        have hinter : 0 ≤ ∑ i ∈ X1 ∩ X2, (max 0 (rowExc c p Y ν i)) ^ τ :=
          Finset.sum_nonneg fun i _ => Real.rpow_nonneg (le_max_left _ _) _
        linarith
      have h1 : scoreObj c p τ qm X1 Y ν ≤ Psi c p τ hm hτ X1 Y := by
        by_cases hX1 : X1.Nonempty
        · exact scoreObj_le_Psi c p τ hm hτ hX1 hY hν.1 hν.2.1 (by rw [hν.2.2]; exact one_pos)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hX1]; dsimp [scoreObj, rowSum]; simp [Psi_nonneg]
      have h2 : scoreObj c p τ qm X2 Y ν ≤ Psi c p τ hm hτ X2 Y := by
        by_cases hX2 : X2.Nonempty
        · exact scoreObj_le_Psi c p τ hm hτ hX2 hY hν.1 hν.2.1 (by rw [hν.2.2]; exact one_pos)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hX2]; dsimp [scoreObj, rowSum]; simp [Psi_nonneg]
      have hmul := mul_le_mul_of_nonneg_right hrow_le hcol_nn
      dsimp [scoreObj] at h1 h2 ⊢
      linarith
    · have h0 : Psi c p τ hm hτ (X1 ∪ X2) Y = 0 := by unfold Psi; simp only [hU, false_and, ↓reduceDIte]
      rw [h0]; linarith [Psi_nonneg c p τ hm hτ X1 Y, Psi_nonneg c p τ hm hτ X2 Y]
  · have h0 : Psi c p τ hm hτ (X1 ∪ X2) Y = 0 := by unfold Psi; simp only [hY, and_false, ↓reduceDIte]
    rw [h0]; linarith [Psi_nonneg c p τ hm hτ X1 Y, Psi_nonneg c p τ hm hτ X2 Y]

private lemma maximizer_fo_opt {m : ℕ} (hm : 2 ≤ m) (hτ : 1 < τ) {X Y : Finset (Fin N)}
    (hX : X.Nonempty) (hY : Y.Nonempty) {ν : Fin N → ℝ}
    (hν : ν ∈ simpY Y)
    (hmax : scoreObj c p τ ((m : ℝ) / ((m : ℝ) - 1)) X Y ν = Psi c p τ hm hτ X Y)
    (hTpos : 0 < rowSum c p τ X Y ν)
    {j : Fin N} (hjY : j ∈ Y) (hνj : 0 < ν j) :
    let qm : ℝ := (m : ℝ) / ((m : ℝ) - 1)
    let T := rowSum c p τ X Y ν
    let Qs := colPowQ qm Y ν
    (ν j) ^ (qm - 1) / Qs =
      ∑ i ∈ X, if 0 < rowExc c p Y ν i then
        ((rowExc c p Y ν i) ^ τ / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)
      else 0 := by
  intro qm T Qs
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hqm1 : 1 < qm := by dsimp [qm]; rw [one_lt_div (by linarith)]; linarith
  have hQs_pos : 0 < Qs := (colPowQ_pos_and_bound hm hY hν).1
  let pert : ℝ → Fin N → ℝ := fun ε => Function.update ν j (ν j + ε)
  let φ : ℝ → ℝ := fun ε => scoreObj c p τ qm X Y (pert ε)
  have hloc : IsLocalMax φ 0 := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hνj] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have hnn : ∀ k ∈ Y, 0 ≤ pert ε k := fun k hk => by
      dsimp [pert]; by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; linarith [(abs_lt.mp hε).1]
      · rw [Function.update_of_ne hkj]; exact hν.1 k hk
    have hsupp : ∀ k ∉ Y, pert ε k = 0 := fun k hk => by
      dsimp [pert]; rw [Function.update_of_ne (fun h => hk (by rwa [h]))]; exact hν.2.1 k hk
    have hsum : 0 < ∑ k ∈ Y, pert ε k := by
      have h1 : 0 < pert ε j := by dsimp [pert]; rw [Function.update_self]; linarith [(abs_lt.mp hε).1]
      exact lt_of_lt_of_le h1 (Finset.single_le_sum hnn hjY)
    have hle := scoreObj_le_Psi c p τ hm hτ hX hY hnn hsupp hsum
    have h0 : φ 0 = Psi c p τ hm hτ X Y := by
      dsimp [φ, pert]; rw [add_zero, Function.update_eq_self]; exact hmax
    rw [h0]; exact hle
  have hd_row : HasDerivAt (fun ε => rowSum c p τ X Y (pert ε))
      (∑ i ∈ X, if 0 < rowExc c p Y ν i then
        τ * (rowExc c p Y ν i) ^ (τ - 1) * ((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) else 0) 0 := by
    dsimp [rowSum]
    refine HasDerivAt.fun_sum fun i _ => ?_
    set a_ij : ℝ := (if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p
    have hlin_eq : ∀ ε, rowExc c p Y (pert ε) i = rowExc c p Y ν i + ε * a_ij := by
      intro ε; dsimp [rowExc, pert, a_ij]
      rw [← Finset.add_sum_erase _ _ hjY, ← Finset.add_sum_erase _ _ hjY, Function.update_self]
      have hrest : ∑ k ∈ Y.erase j, Function.update ν j (ν j + ε) k * ((if k ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) =
          ∑ k ∈ Y.erase j, ν k * ((if k ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) :=
        Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest]; ring
    have hdl : HasDerivAt (fun ε => rowExc c p Y (pert ε) i) a_ij 0 := by
      have hraw := (hasDerivAt_const (0 : ℝ) (rowExc c p Y ν i)).add ((hasDerivAt_id (0 : ℝ)).mul_const a_ij)
      have hder : a_ij = 0 + 1 * a_ij := by ring
      rw [hder]
      exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by simp [hlin_eq])
    have hval0 : rowExc c p Y (pert 0) i = rowExc c p Y ν i := by rw [hlin_eq 0]; ring
    have hdc := (hasDerivAt_posPart_rpow hτ (rowExc c p Y (pert 0) i)).comp 0 hdl
    rw [hval0] at hdc
    have hder : (if 0 < rowExc c p Y ν i then τ * rowExc c p Y ν i ^ (τ - 1) * a_ij else 0) =
        (if 0 < rowExc c p Y ν i then τ * rowExc c p Y ν i ^ (τ - 1) else 0) * a_ij := by
      split_ifs <;> ring
    rw [hder]; exact hdc
  have hd_col : HasDerivAt (fun ε => (colPowQ qm Y (pert ε)) ^ (-τ / qm))
      ((-τ / qm) * (qm * (ν j) ^ (qm - 1)) * Qs ^ (-τ / qm - 1)) 0 := by
    have hq_eq : ∀ ε, colPowQ qm Y (pert ε) = Qs - (ν j) ^ qm + (ν j + ε) ^ qm := by
      intro ε; dsimp [colPowQ, Qs, pert]
      rw [← Finset.add_sum_erase _ _ hjY, ← Finset.add_sum_erase _ _ hjY, Function.update_self]
      have hrest : ∑ k ∈ Y.erase j, (Function.update ν j (ν j + ε) k) ^ qm = ∑ k ∈ Y.erase j, (ν k) ^ qm :=
        Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest]; ring
    have hd1 : HasDerivAt (fun ε => colPowQ qm Y (pert ε)) (qm * (ν j) ^ (qm - 1)) 0 := by
      have hadd := ((hasDerivAt_const (0 : ℝ) (ν j)).add (hasDerivAt_id (0 : ℝ))).rpow_const (p := qm) (Or.inl (by simpa using ne_of_gt hνj))
      have hfull := (hasDerivAt_const (0 : ℝ) (Qs - (ν j) ^ qm)).add hadd
      have hder : qm * (ν j) ^ (qm - 1) = 0 + (0 + 1) * qm * (ν j + 0) ^ (qm - 1) := by simp
      rw [hder]
      exact hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by simp [hq_eq])
    have h0val : colPowQ qm Y (pert 0) = Qs := by rw [hq_eq 0]; ring
    have hd2 := hd1.rpow_const (p := -τ / qm) (Or.inl (by rw [h0val]; exact ne_of_gt hQs_pos))
    rw [h0val] at hd2
    have hder : (-τ / qm) * (qm * (ν j) ^ (qm - 1)) * Qs ^ (-τ / qm - 1) =
        (qm * (ν j) ^ (qm - 1)) * (-τ / qm) * Qs ^ (-τ / qm - 1) := by ring
    rw [hder]; exact hd2
  have hd_φ := hd_row.mul hd_col
  have hzero := hloc.hasDerivAt_eq_zero hd_φ
  have h0row : rowSum c p τ X Y (pert 0) = T := by dsimp [pert, T]; rw [add_zero, Function.update_eq_self]
  have h0col : colPowQ qm Y (pert 0) = Qs := by dsimp [pert, Qs]; rw [add_zero, Function.update_eq_self]
  rw [h0row, h0col] at hzero
  have hpow_rel : Qs ^ (-τ / qm) = Qs * Qs ^ (-τ / qm - 1) := by
    have hne : (1 : ℝ) + (-τ / qm - 1) ≠ 0 := by
      rw [show (1 : ℝ) + (-τ / qm - 1) = -τ / qm by ring]
      exact div_ne_zero (by linarith) (by linarith)
    rw [← Real.rpow_one_add' (le_of_lt hQs_pos) hne]
    congr 1; ring
  have hfac_ne : τ * T * Qs ^ (-τ / qm - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (ne_of_gt hTpos)) (ne_of_gt (Real.rpow_pos_of_pos hQs_pos _))
  have hqm_ne : qm ≠ 0 := by linarith
  have hsum_eq : ∑ i ∈ X, (if 0 < rowExc c p Y ν i then
      τ * (rowExc c p Y ν i) ^ (τ - 1) * ((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) else 0) =
      τ * T * (∑ i ∈ X, if 0 < rowExc c p Y ν i then
        ((rowExc c p Y ν i) ^ τ / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hxi : 0 < rowExc c p Y ν i
    · simp only [hxi, ↓reduceIte]
      have hxne : rowExc c p Y ν i ≠ 0 := ne_of_gt hxi
      have hpowx : (rowExc c p Y ν i) ^ τ / rowExc c p Y ν i = (rowExc c p Y ν i) ^ (τ - 1) := by
        rw [Real.rpow_sub hxi, Real.rpow_one]
      have hTne : T ≠ 0 := ne_of_gt hTpos
      rw [← hpowx]; field_simp [hTne, hxne]
    · simp only [hxi, ↓reduceIte, mul_zero]
  rw [hsum_eq, hpow_rel] at hzero
  have hcancel : (τ * T * Qs ^ (-τ / qm - 1)) *
      (Qs * (∑ i ∈ X, if 0 < rowExc c p Y ν i then
        ((rowExc c p Y ν i) ^ τ / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i) else 0) -
       (ν j) ^ (qm - 1)) = 0 := by
    have hqsimp : (-τ / qm) * (qm * (ν j) ^ (qm - 1)) = -τ * (ν j) ^ (qm - 1) := by
      field_simp [hqm_ne]
    rw [hqsimp] at hzero
    linarith
  have hdiff := (mul_eq_zero.mp hcancel).resolve_left hfac_ne
  rw [div_eq_iff (ne_of_gt hQs_pos)]
  linarith

private lemma maximizer_restrict {m : ℕ} (hm : 2 ≤ m) (hτ : 1 < τ) {X Y : Finset (Fin N)}
    (_hX : X.Nonempty) (hY : Y.Nonempty) {ν : Fin N → ℝ}
    (hν : ν ∈ simpY Y)
    (hmax : scoreObj c p τ ((m : ℝ) / ((m : ℝ) - 1)) X Y ν = Psi c p τ hm hτ X Y)
    (hTpos : 0 < rowSum c p τ X Y ν)
    {C : Finset (Fin N)} (_hCX : C ⊆ X) (V : Finset (Fin N)) (hVY : V ⊆ Y) :
    let qm : ℝ := (m : ℝ) / ((m : ℝ) - 1)
    let T := rowSum c p τ X Y ν
    let Qs := colPowQ qm Y ν
    let uC := ∑ i ∈ C, if 0 < rowExc c p Y ν i then (rowExc c p Y ν i) ^ τ / T else 0
    let ρ (j : Fin N) : ℝ := (ν j) ^ qm / Qs
    let DC (j : Fin N) : ℝ :=
      if 0 < ν j then
        (1 / (uC * ((ν j) ^ (qm - 1) / Qs))) *
          ∑ i ∈ C, if 0 < rowExc c p Y ν i then
            ((rowExc c p Y ν i) ^ τ / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)
          else 0
      else 0
    0 < uC →
      uC * (∑ j ∈ V, ρ j * (max 0 (DC j)) ^ m) ^ (τ / (m : ℝ)) * Psi c p τ hm hτ X Y ≤
        Psi c p τ hm hτ C V := by
  intro qm T Qs uC ρ DC huC
  set Im : ℝ := ∑ j ∈ V, ρ j * (max 0 (DC j)) ^ m
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hqm1 : 1 < qm := by dsimp [qm]; rw [one_lt_div (by linarith)]; linarith
  have hQs_pos : 0 < Qs := (colPowQ_pos_and_bound hm hY hν).1
  have hIm_nn : 0 ≤ Im :=
    Finset.sum_nonneg fun j hj => mul_nonneg (div_nonneg (Real.rpow_nonneg (hν.1 j (hVY hj)) _) (le_of_lt hQs_pos))
      (pow_nonneg (le_max_left _ _) m)
  rcases eq_or_lt_of_le hIm_nn with hIm0 | hIm_pos
  · rw [← hIm0, Real.zero_rpow (by positivity), mul_zero, zero_mul]
    exact Psi_nonneg c p τ hm hτ C V
  ·
    have hCne : C.Nonempty := by
      by_contra h; dsimp [uC] at huC; rw [Finset.not_nonempty_iff_eq_empty.mp h] at huC; simp at huC
    have hVne : V.Nonempty := by
      by_contra h; dsimp [Im] at hIm_pos; rw [Finset.not_nonempty_iff_eq_empty.mp h] at hIm_pos; simp at hIm_pos
    let g : Fin N → ℝ := fun j => if j ∈ V then (max 0 (DC j)) ^ (m - 1) else 0
    let νt : Fin N → ℝ := fun j => ν j * g j
    have hνt_nn : ∀ j ∈ V, 0 ≤ νt j := fun j hj => by
      dsimp [νt, g]; simp only [hj, ↓reduceIte]; exact mul_nonneg (hν.1 j (hVY hj)) (pow_nonneg (le_max_left _ _) _)
    have hνt_supp : ∀ j ∉ V, νt j = 0 := fun j hj => by dsimp [νt, g]; simp only [hj, ↓reduceIte, mul_zero]
    have hνt_sum : 0 < ∑ j ∈ V, νt j := by
      have hnn := Finset.sum_nonneg hνt_nn
      by_contra hle
      have h0 : ∑ j ∈ V, νt j = 0 := le_antisymm (not_lt.mp hle) hnn
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hνt_nn).mp h0
      have hIm0 : Im = 0 := Finset.sum_eq_zero fun j hj => by
        have hzj := hall j hj
        dsimp [νt, g] at hzj; simp only [hj, ↓reduceIte] at hzj
        rcases mul_eq_zero.mp hzj with hν0 | hg0
        · dsimp [ρ]; rw [hν0, Real.zero_rpow (by linarith), zero_div, zero_mul]
        · have hmax0 : max 0 (DC j) = 0 := eq_zero_of_pow_eq_zero hg0
          rw [hmax0, zero_pow (by omega), mul_zero]
      linarith
    have hle_Psi := scoreObj_le_Psi c p τ hm hτ hCne hVne hνt_nn hνt_supp hνt_sum
    have hmqm : ((m - 1 : ℕ) : ℝ) * qm = (m : ℝ) := by
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ m))
      rw [hsub]; dsimp [qm]; field_simp [ne_of_gt (by linarith : (0 : ℝ) < (m : ℝ) - 1)]
    have hcol_t : colPowQ qm V νt = Qs * Im := by
      dsimp [colPowQ, νt, g, Im, ρ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [hj, ↓reduceIte]
      rw [Real.mul_rpow (hν.1 j (hVY hj)) (pow_nonneg (le_max_left _ _) _),
        ← Real.rpow_natCast (max 0 (DC j)) (m - 1), ← Real.rpow_mul (le_max_left _ _), hmqm,
        Real.rpow_natCast, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hQs_pos)]
    set Cpos : Finset (Fin N) := C.filter fun i => 0 < rowExc c p Y ν i
    have huC_eq : uC = ∑ i ∈ Cpos, (rowExc c p Y ν i) ^ τ / T := by
      dsimp [uC, Cpos]; rw [Finset.sum_filter]
    have hrow_t : T * uC * Im ^ τ ≤ rowSum c p τ C V νt := by
      have hdrop : ∑ i ∈ Cpos, (max 0 (rowExc c p V νt i)) ^ τ ≤ rowSum c p τ C V νt := by
        dsimp [rowSum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => Real.rpow_nonneg (le_max_left _ _) _
      have hw_nn : ∀ i ∈ Cpos, 0 ≤ ((rowExc c p Y ν i) ^ τ / T) / uC := fun i hi => by
        have hxi := (Finset.mem_filter.mp hi).2; positivity
      have hw_sum : ∑ i ∈ Cpos, ((rowExc c p Y ν i) ^ τ / T) / uC = 1 := by
        rw [← Finset.sum_div, ← huC_eq, div_self (ne_of_gt huC)]
      have hjens := (convexOn_posPart_rpow hτ).map_sum_le (t := Cpos)
        (w := fun i => ((rowExc c p Y ν i) ^ τ / T) / uC)
        (p := fun i => rowExc c p V νt i / rowExc c p Y ν i) hw_nn hw_sum (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at hjens
      have havg : ∑ i ∈ Cpos, (((rowExc c p Y ν i) ^ τ / T) / uC) * (rowExc c p V νt i / rowExc c p Y ν i) = Im := by
        have hrew_i : ∀ i ∈ Cpos, rowExc c p V νt i =
            ∑ j ∈ V, νt j * ((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) := fun i _ => by
          dsimp [rowExc]; refine Finset.sum_congr rfl fun j hj => ?_
          have hmem : (j ∈ colorNbhd c V 0 i) ↔ (j ∈ colorNbhd c Y 0 i) := by
            simp [colorNbhd, hj, hVY hj]
          simp [hmem]
        calc ∑ i ∈ Cpos, (((rowExc c p Y ν i) ^ τ / T) / uC) * (rowExc c p V νt i / rowExc c p Y ν i)
            = ∑ i ∈ Cpos, ∑ j ∈ V, (((rowExc c p Y ν i) ^ τ / T) / uC) *
                (νt j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hrew_i i hi, Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j ∈ V, ∑ i ∈ Cpos, (((rowExc c p Y ν i) ^ τ / T) / uC) *
                (νt j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) := Finset.sum_comm
          _ = ∑ j ∈ V, ρ j * (max 0 (DC j)) ^ m := by
              refine Finset.sum_congr rfl fun j hj => ?_
              by_cases hνj : 0 < ν j
              · have hνj_ne : ν j ≠ 0 := ne_of_gt hνj
                have hpow_j : ν j * ((ν j) ^ (qm - 1) / Qs) = ρ j := by
                  dsimp [ρ]; rw [← mul_div_assoc, ← Real.rpow_one_add' (le_of_lt hνj) (by linarith : (1 : ℝ) + (qm - 1) ≠ 0)]
                  congr 2; ring
                have hinner : ∑ i ∈ Cpos, (((rowExc c p Y ν i) ^ τ / T) / uC) *
                    (νt j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) =
                    ρ j * (g j * DC j) := by
                  dsimp [DC, Cpos]
                  rw [ite_eq_left hνj, Finset.sum_filter]
                  have hsum_pull : ∑ i ∈ C, (if 0 < rowExc c p Y ν i then
                      (((rowExc c p Y ν i) ^ τ / T) / uC) *
                      (νt j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) else 0) =
                      (νt j / uC) * ∑ i ∈ C, if 0 < rowExc c p Y ν i then
                        ((rowExc c p Y ν i) ^ τ / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i) else 0 := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    split_ifs <;> ring
                  rw [hsum_pull]
                  have hyj_ne : (ν j) ^ (qm - 1) / Qs ≠ 0 := div_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hνj _)) (ne_of_gt hQs_pos)
                  have huC_ne : uC ≠ 0 := ne_of_gt huC
                  dsimp [νt]
                  set Ssum : ℝ := ∑ i ∈ C, if 0 < rowExc c p Y ν i then
                    ((rowExc c p Y ν i) ^ τ / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i) else 0
                  calc (ν j * g j / uC) * Ssum
                      = (ν j * ((ν j) ^ (qm - 1) / Qs)) * (g j * (1 / (uC * ((ν j) ^ (qm - 1) / Qs)) * Ssum)) := by
                        field_simp [huC_ne, hyj_ne]
                    _ = ρ j * (g j * (1 / (uC * ((ν j) ^ (qm - 1) / Qs)) * Ssum)) := by rw [hpow_j]
                rw [hinner]
                dsimp [g]; simp only [hj, ↓reduceIte]
                by_cases hDC : 0 ≤ DC j
                · rw [max_eq_right hDC, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
                · push Not at hDC
                  rw [max_eq_left (le_of_lt hDC), zero_pow (by omega), zero_pow (by omega), zero_mul, mul_zero]
              · have hν0 : ν j = 0 := le_antisymm (not_lt.mp hνj) (hν.1 j (hVY hj))
                dsimp [νt, ρ]; rw [hν0, Real.zero_rpow (by linarith), zero_div, zero_mul, zero_mul]
                exact Finset.sum_eq_zero fun i _ => by ring
      rw [havg, max_eq_right (le_of_lt hIm_pos)] at hjens
      have hrhs : T * uC * ∑ i ∈ Cpos, (((rowExc c p Y ν i) ^ τ / T) / uC) * (max 0 (rowExc c p V νt i / rowExc c p Y ν i)) ^ τ =
          ∑ i ∈ Cpos, (max 0 (rowExc c p V νt i)) ^ τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hxi : 0 < rowExc c p Y ν i := (Finset.mem_filter.mp hi).2
        have hmax_div : max 0 (rowExc c p V νt i / rowExc c p Y ν i) = max 0 (rowExc c p V νt i) / rowExc c p Y ν i := by
          rcases le_total 0 (rowExc c p V νt i) with h | h
          · rw [max_eq_right h, max_eq_right (div_nonneg h (le_of_lt hxi))]
          · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h (le_of_lt hxi)), zero_div]
        rw [hmax_div, Real.div_rpow (le_max_left _ _) (le_of_lt hxi)]
        have hTne : T ≠ 0 := ne_of_gt hTpos
        have huCne : uC ≠ 0 := ne_of_gt huC
        have hxτ : (rowExc c p Y ν i) ^ τ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hxi τ)
        field_simp [hTne, huCne, hxτ]
      have hmul := mul_le_mul_of_nonneg_left hjens (mul_nonneg (le_of_lt hTpos) (le_of_lt huC))
      linarith
    have hscore : uC * Im ^ (τ / (m : ℝ)) * Psi c p τ hm hτ X Y ≤ scoreObj c p τ qm C V νt := by
      rw [← hmax]; dsimp [scoreObj]
      rw [hcol_t, Real.mul_rpow (le_of_lt hQs_pos) (le_of_lt hIm_pos)]
      have hpow_comb : Im ^ τ * Im ^ (-τ / qm) = Im ^ (τ / (m : ℝ)) := by
        rw [← Real.rpow_add hIm_pos]
        congr 1
        dsimp [qm]
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        have hm1ne : (m : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hm0, hm1ne]; ring
      have hcol_nn : 0 ≤ (Qs ^ (-τ / qm) * Im ^ (-τ / qm)) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hrow_t hcol_nn
      calc uC * Im ^ (τ / (m : ℝ)) * (T * Qs ^ (-τ / qm))
          = (T * uC * Im ^ τ) * (Qs ^ (-τ / qm) * Im ^ (-τ / qm)) := by
            rw [← hpow_comb]; ring
        _ ≤ rowSum c p τ C V νt * (Qs ^ (-τ / qm) * Im ^ (-τ / qm)) := hmul
    exact le_trans hscore hle_Psi

end ScoreFunctional


private lemma tilt_F_mono {p h A1 A2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hph : p ≤ h) (_hh1 : h ≤ 1)
    (hA1 : 0 < A1) (hA12 : A1 ≤ A2) :
    p * Real.exp A1 + (1 - p) * Real.exp (-p * A1 / (1 - p)) ≤
      (if h < 1 then h * Real.exp A2 + (1 - h) * Real.exp (-h * A2 / (1 - h)) else Real.exp A2) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hA2 : 0 < A2 := lt_of_lt_of_le hA1 hA12
  have hstepA : p * Real.exp A1 + (1 - p) * Real.exp (-p * A1 / (1 - p)) ≤
      p * Real.exp A2 + (1 - p) * Real.exp (-p * A2 / (1 - p)) := by
    let gA : ℝ → ℝ := fun A => p * Real.exp A + (1 - p) * Real.exp (-p * A / (1 - p))
    have hdA : ∀ A : ℝ, HasDerivAt gA (p * (Real.exp A - Real.exp (-p * A / (1 - p)))) A := fun A => by
      have hd1 := (Real.hasDerivAt_exp A).const_mul p
      have hlin : HasDerivAt (fun x => -p * x / (1 - p)) (-p / (1 - p)) A := by
        have h := ((hasDerivAt_id A).const_mul (-p)).div_const (1 - p)
        have hfun : (fun x : ℝ => -p * x / (1 - p)) = fun y => (-p * id y) / (1 - p) := by funext x; simp
        have hder : -p / (1 - p) = (-p * 1) / (1 - p) := by ring
        rw [hfun, hder]; exact h
      have hd2 := ((Real.hasDerivAt_exp _).comp A hlin).const_mul (1 - p)
      have hsum := hd1.add hd2
      have hfun : gA = (fun y => p * Real.exp y) + fun y => (1 - p) * (Real.exp ∘ fun x => -p * x / (1 - p)) y := by
        funext x; simp only [gA, Pi.add_apply, Function.comp_apply]
      have hder : p * (Real.exp A - Real.exp (-p * A / (1 - p))) =
          p * Real.exp A + (1 - p) * (Real.exp (-p * A / (1 - p)) * (-p / (1 - p))) := by
        field_simp [ne_of_gt h1p]; ring
      rw [hfun, hder]; exact hsum
    have hmonoA : MonotoneOn gA (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun A _ => (hdA A).continuousAt.continuousWithinAt)
        (fun A _ => (hdA A).differentiableAt.differentiableWithinAt)
        (fun A hA => by
          rw [(hdA A).deriv]
          have hA0 : 0 ≤ A := interior_subset hA
          have hneg : -p * A / (1 - p) ≤ A := by
            rw [div_le_iff₀ h1p]; nlinarith
          have : Real.exp (-p * A / (1 - p)) ≤ Real.exp A := Real.exp_le_exp.mpr hneg
          nlinarith)
    exact hmonoA (le_of_lt hA1) (le_of_lt hA2) hA12
  split_ifs with hhlt
  · let gx : ℝ → ℝ := fun x => x * Real.exp A2 + (1 - x) * Real.exp (-x * A2 / (1 - x))
    have hdx : ∀ x ∈ Set.Icc p h,
        HasDerivAt gx (Real.exp (-x * A2 / (1 - x)) * (Real.exp (A2 / (1 - x)) - (1 + A2 / (1 - x)))) x := by
      intro x hx
      have h1x : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 hhlt)
      have hd1 : HasDerivAt (fun t => t * Real.exp A2) (Real.exp A2) x := by
        simpa using (hasDerivAt_id x).mul_const (Real.exp A2)
      have harg : HasDerivAt (fun t => -t * A2 / (1 - t)) (-A2 / (1 - x) ^ 2) x := by
        have h := ((hasDerivAt_id x).neg.mul_const A2).div ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) (ne_of_gt h1x)
        have hfun : (fun t : ℝ => -t * A2 / (1 - t)) = (fun y => -id y * A2) / ((fun _ : ℝ => (1 : ℝ)) - id) := by
          funext t; simp only [Pi.div_apply, Pi.sub_apply, id_eq]
        have hder : -A2 / (1 - x) ^ 2 = (-1 * A2 * (1 - x) - (-x * A2) * (0 - 1)) / (1 - x) ^ 2 := by ring
        rw [hfun, hder]; exact h
      have hd2 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul ((Real.hasDerivAt_exp _).comp x harg)
      have hsum := hd1.add hd2
      have hfun : gx = (fun t => t * Real.exp A2) + (((fun _ : ℝ => (1 : ℝ)) - id) * (Real.exp ∘ fun t => -t * A2 / (1 - t))) := by
        funext t; simp only [gx, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, id_eq]
      have hder : Real.exp (-x * A2 / (1 - x)) * (Real.exp (A2 / (1 - x)) - (1 + A2 / (1 - x))) =
          Real.exp A2 + ((0 - 1) * Real.exp (-x * A2 / (1 - x)) + (1 - x) * (Real.exp (-x * A2 / (1 - x)) * (-A2 / (1 - x) ^ 2))) := by
        have hexp_eq : Real.exp (-x * A2 / (1 - x)) * Real.exp (A2 / (1 - x)) = Real.exp A2 := by
          rw [← Real.exp_add]; congr 1; field_simp [ne_of_gt h1x]; ring
        have h1xne : 1 - x ≠ 0 := ne_of_gt h1x
        calc Real.exp (-x * A2 / (1 - x)) * (Real.exp (A2 / (1 - x)) - (1 + A2 / (1 - x)))
            = Real.exp (-x * A2 / (1 - x)) * Real.exp (A2 / (1 - x)) - Real.exp (-x * A2 / (1 - x)) * (1 + A2 / (1 - x)) := by ring
          _ = Real.exp A2 - Real.exp (-x * A2 / (1 - x)) * (1 + A2 / (1 - x)) := by rw [hexp_eq]
          _ = Real.exp A2 + ((0 - 1) * Real.exp (-x * A2 / (1 - x)) + (1 - x) * (Real.exp (-x * A2 / (1 - x)) * (-A2 / (1 - x) ^ 2))) := by
              field_simp [h1xne]; ring
      rw [hfun, hder]; exact hsum
    have hmonox : MonotoneOn gx (Set.Icc p h) :=
      monotoneOn_of_deriv_nonneg (convex_Icc p h)
        (fun x hx => (hdx x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hdx x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' := interior_subset hx
          rw [(hdx x hx').deriv]
          have h1x : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx'.2 hhlt)
          have hge := Real.add_one_le_exp (A2 / (1 - x))
          exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith))
    exact le_trans hstepA (hmonox (Set.left_mem_Icc.mpr hph) (Set.right_mem_Icc.mpr hph) hph)
  · have hneg : -p * A2 / (1 - p) ≤ A2 := by rw [div_le_iff₀ h1p]; nlinarith
    have hexp := Real.exp_le_exp.mpr hneg
    have : p * Real.exp A2 + (1 - p) * Real.exp (-p * A2 / (1 - p)) ≤ p * Real.exp A2 + (1 - p) * Real.exp A2 := by
      nlinarith
    linarith

private lemma one_add_pow_ge_choose_term {x : ℝ} (hx : 0 ≤ x) {m ℓ : ℕ} (hm : 2 * ℓ ≤ m) :
    ((m : ℝ) * x / 2) ^ ℓ / (Nat.factorial ℓ : ℝ) ≤ (1 + x) ^ m := by
  have hbin := add_pow x 1 m
  rw [add_comm x 1] at hbin
  have hmem : ℓ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hsingle : x ^ ℓ * 1 ^ (m - ℓ) * (Nat.choose m ℓ : ℝ) ≤ (1 + x) ^ m := by
    rw [hbin]
    exact Finset.single_le_sum (f := fun i => x ^ i * (1 : ℝ) ^ (m - i) * (Nat.choose m i : ℝ))
      (fun i _ => mul_nonneg (mul_nonneg (pow_nonneg hx i) (pow_nonneg zero_le_one _)) (Nat.cast_nonneg _)) hmem
  rw [one_pow, mul_one] at hsingle
  have hdesc : ∀ k : ℕ, 2 * k ≤ m → ((m : ℝ) / 2) ^ k ≤ (Nat.descFactorial m k : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul, mul_comm ((m - k : ℕ) : ℝ)]
      have hprev := ih (by omega)
      have hfac : (m : ℝ) / 2 ≤ ((m - k : ℕ) : ℝ) := by
        have hnat : m ≤ 2 * (m - k) := by omega
        have hR : (m : ℝ) ≤ 2 * ((m - k : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      exact mul_le_mul hprev hfac (by positivity) (Nat.cast_nonneg _)
  have hch_eq : (Nat.choose m ℓ : ℝ) * (Nat.factorial ℓ : ℝ) = (Nat.descFactorial m ℓ : ℝ) := by
    have hnat : Nat.choose m ℓ * Nat.factorial ℓ = Nat.descFactorial m ℓ := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  have hmul : ((m : ℝ) * x / 2) ^ ℓ = ((m : ℝ) / 2) ^ ℓ * x ^ ℓ := by rw [← mul_pow]; congr 1; ring
  rw [hmul, div_le_iff₀ hfac_pos]
  calc ((m : ℝ) / 2) ^ ℓ * x ^ ℓ ≤ (Nat.descFactorial m ℓ : ℝ) * x ^ ℓ :=
        mul_le_mul_of_nonneg_right (hdesc ℓ hm) (pow_nonneg hx ℓ)
    _ = (x ^ ℓ * (Nat.choose m ℓ : ℝ)) * (Nat.factorial ℓ : ℝ) := by rw [← hch_eq]; ring
    _ ≤ (1 + x) ^ m * (Nat.factorial ℓ : ℝ) := mul_le_mul_of_nonneg_right hsingle (le_of_lt hfac_pos)

private lemma two_part_pow_mono {h δ1 δ2 : ℝ} {m : ℕ} (hh0 : 0 < h) (hh1 : h < 1) (hm : 2 ≤ m)
    (hδ1 : 0 ≤ δ1) (hδ12 : δ1 ≤ δ2) :
    h * (1 + δ1) ^ m + (1 - h) * (max 0 (1 - h * δ1 / (1 - h))) ^ m ≤
      h * (1 + δ2) ^ m + (1 - h) * (max 0 (1 - h * δ2 / (1 - h))) ^ m := by
  have h1h : 0 < 1 - h := sub_pos.mpr hh1
  have hm1 : 1 < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  let φ : ℝ → ℝ := fun δ => h * (1 + δ) ^ m + (1 - h) * (max 0 (1 - h * δ / (1 - h))) ^ (m : ℝ)
  have hφ_eq : ∀ δ, φ δ = h * (1 + δ) ^ m + (1 - h) * (max 0 (1 - h * δ / (1 - h))) ^ m := fun δ => by
    dsimp [φ]; rw [Real.rpow_natCast]
  rw [← hφ_eq δ1, ← hφ_eq δ2]
  have hd : ∀ δ : ℝ, HasDerivAt φ
      ((m : ℝ) * h * ((1 + δ) ^ (m - 1) - (if 0 < 1 - h * δ / (1 - h) then (1 - h * δ / (1 - h)) ^ ((m : ℝ) - 1) else 0))) δ := by
    intro δ
    have hd1 : HasDerivAt (fun x => h * (1 + x) ^ m) (h * ((m : ℝ) * (1 + δ) ^ (m - 1))) δ := by
      have hraw := (((hasDerivAt_const δ (1 : ℝ)).add (hasDerivAt_id δ)).pow m).const_mul h
      have hfun : (fun x : ℝ => h * (1 + x) ^ m) = fun y => h * ((((fun _ : ℝ => (1 : ℝ)) + id : ℝ → ℝ) y) ^ m) := by
        funext x; simp
      have hder : h * ((m : ℝ) * (1 + δ) ^ (m - 1)) = h * ((m : ℝ) * (1 + δ) ^ (m - 1) * (0 + 1)) := by ring
      rw [hfun, hder]; exact hraw
    have hlin : HasDerivAt (fun x => 1 - h * x / (1 - h)) (-h / (1 - h)) δ := by
      have hraw := (hasDerivAt_const δ (1 : ℝ)).sub (((hasDerivAt_id δ).const_mul h).div_const (1 - h))
      have hfun : (fun x : ℝ => 1 - h * x / (1 - h)) = (fun _ : ℝ => (1 : ℝ)) - fun y => (h * id y) / (1 - h) := by
        funext x; simp
      have hder : -h / (1 - h) = 0 - (h * 1) / (1 - h) := by ring
      rw [hfun, hder]; exact hraw
    have hd2 := ((hasDerivAt_posPart_rpow hm1 (1 - h * δ / (1 - h))).comp δ hlin).const_mul (1 - h)
    have hsum := hd1.add hd2
    have hfun : φ = (fun x => h * (1 + x) ^ m) + fun y => (1 - h) * ((fun x => (max 0 x) ^ (m : ℝ)) ∘ fun x => 1 - h * x / (1 - h)) y := by
      funext x; simp only [φ, Pi.add_apply, Function.comp_apply]
    have hder : (m : ℝ) * h * ((1 + δ) ^ (m - 1) - (if 0 < 1 - h * δ / (1 - h) then (1 - h * δ / (1 - h)) ^ ((m : ℝ) - 1) else 0)) =
        h * ((m : ℝ) * (1 + δ) ^ (m - 1)) +
        (1 - h) * ((if 0 < 1 - h * δ / (1 - h) then (m : ℝ) * (1 - h * δ / (1 - h)) ^ ((m : ℝ) - 1) else 0) * (-h / (1 - h))) := by
      split_ifs <;> field_simp [ne_of_gt h1h] <;> ring
    rw [hfun, hder]; exact hsum
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun δ _ => (hd δ).continuousAt.continuousWithinAt)
      (fun δ _ => (hd δ).differentiableAt.differentiableWithinAt)
      (fun δ hδ => by
        have hδ0 : 0 ≤ δ := interior_subset hδ
        rw [(hd δ).deriv]
        have hpow_ge : (if 0 < 1 - h * δ / (1 - h) then (1 - h * δ / (1 - h)) ^ ((m : ℝ) - 1) else 0) ≤ (1 + δ) ^ (m - 1) := by
          split_ifs with hp
          · have hsub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ m)).symm
            rw [hsub, Real.rpow_natCast]
            have hle : 1 - h * δ / (1 - h) ≤ 1 + δ := by
              have : 0 ≤ h * δ / (1 - h) := by positivity
              linarith
            exact pow_le_pow_left₀ (le_of_lt hp) hle (m - 1)
          · exact pow_nonneg (by linarith) (m - 1)
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hpow_ge))
  exact hmono hδ1 (le_trans hδ1 hδ12) hδ12

private lemma tendsto_mul_one_sub_exp_div {m L : ℕ → ℝ} {L0 : ℝ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hL : Filter.Tendsto L Filter.atTop (nhds L0)) (hLpos : 0 < L0) :
    Filter.Tendsto (fun n => m n * (1 - Real.exp (-L n / m n))) Filter.atTop (nhds L0) := by
  have hinv : Filter.Tendsto (fun n => 1 / m n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hm
  have hev_m : ∀ᶠ n in Filter.atTop, 0 < m n := hm.eventually (Filter.eventually_gt_atTop 0)
  have hev_L : ∀ᶠ n in Filter.atTop, 0 < L n := hL.eventually (lt_mem_nhds hLpos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [mul_zero, sub_zero] using hL.sub ((hL.mul hL).mul hinv)) hL ?_ ?_
  · filter_upwards [hev_m, hev_L] with n hmn hLn
    set x : ℝ := L n / m n
    have hx_pos : 0 < x := div_pos hLn hmn
    have hinv_le : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith only [hx_pos]) (by linarith only [Real.add_one_le_exp x])
    have hsub : x - x ^ 2 ≤ 1 - Real.exp (-x) := by
      have h1 : x / (1 + x) ≤ 1 - Real.exp (-x) := by
        have h1x : 0 < 1 + x := by linarith only [hx_pos]
        have : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp [ne_of_gt h1x]; ring
        linarith only [hinv_le, this]
      have h2 : x - x ^ 2 ≤ x / (1 + x) := by
        rw [le_div_iff₀ (by linarith only [hx_pos] : 0 < 1 + x)]
        have : x - (x - x ^ 2) * (1 + x) = x ^ 3 := by ring
        nlinarith only [this, pow_nonneg (le_of_lt hx_pos) 3]
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hmn)
    have hrew1 : m n * (x - x ^ 2) = L n - L n * L n * (m n)⁻¹ := by dsimp [x]; field_simp [ne_of_gt hmn]
    have hrew2 : -L n / m n = -x := by dsimp [x]; ring
    rw [hrew2, ← hrew1]
    exact hmul
  · filter_upwards [hev_m] with n hmn
    have h1 : 1 - Real.exp (-L n / m n) ≤ L n / m n := by
      have hexp := Real.add_one_le_exp (-L n / m n)
      have hneg : -L n / m n = -(L n / m n) := neg_div (m n) (L n)
      linarith only [hexp, hneg]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hmn)
    rwa [mul_div_cancel₀ _ (ne_of_gt hmn)] at h2

private lemma tendsto_one_add_pow_of_mul {m : ℕ → ℕ} {d : ℕ → ℝ} {A : ℝ}
    (hm : Filter.Tendsto (fun n => (m n : ℝ)) Filter.atTop Filter.atTop)
    (hmd : Filter.Tendsto (fun n => (m n : ℝ) * d n) Filter.atTop (nhds A)) :
    Filter.Tendsto (fun n => (1 + d n) ^ m n) Filter.atTop (nhds (Real.exp A)) := by
  have hev_m : ∀ᶠ n in Filter.atTop, (0 : ℝ) < m n := hm.eventually (Filter.eventually_gt_atTop 0)
  have hd_zero : Filter.Tendsto d Filter.atTop (nhds 0) := by
    have hmul := hmd.mul (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hm)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hev_m] with n hmn
    field_simp [ne_of_gt hmn]
  have hlog : Filter.Tendsto (fun n => (m n : ℝ) * Real.log (1 + d n)) Filter.atTop (nhds A) := by
    have hball := hd_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [mul_zero, sub_zero] using hmd.sub ((tendsto_const_nhds (x := (2 : ℝ)).mul hmd).mul hd_zero)) hmd ?_ ?_
    · filter_upwards [hev_m, hball] with n hmn hn
      simp only [Real.dist_eq, sub_zero] at hn
      have hlb := (log_one_add_bounds (le_of_lt hn)).1
      have hmul := mul_le_mul_of_nonneg_left hlb (le_of_lt hmn)
      have hrew : (m n : ℝ) * (d n - 2 * (d n) ^ 2) = (m n : ℝ) * d n - 2 * ((m n : ℝ) * d n) * d n := by ring
      linarith only [hmul, hrew]
    · filter_upwards [hev_m, hball] with n hmn hn
      simp only [Real.dist_eq, sub_zero] at hn
      exact mul_le_mul_of_nonneg_left (log_one_add_bounds (le_of_lt hn)).2 (le_of_lt hmn)
  refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
  filter_upwards [hd_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  simp only [Real.dist_eq, sub_zero] at hn
  have hpos : 0 < 1 + d n := by linarith only [(abs_lt.mp hn).1]
  dsimp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log hpos]

private lemma one_walk_seq_contradiction {p y z J a μ : ℝ} {Mbase : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hJ0 : 0 < J) (hμ0 : 0 < μ)
    (ho1a : -Real.log (1 - y) + y * (1 - z) / z < J * (a + Real.log p))
    (ho1b : μ < Real.exp (-(-Real.log y - (1 - z) * (1 - y) + J * divK p z)))
    (hM2 : 2 ≤ Mbase)
    (hex : let w : ℝ := 1 / J; let mseq : ℕ → ℕ := fun k => Mbase + k
      ∀ k : ℕ, ∃ (uk hk ImCk : ℝ),
        0 ≤ uk ∧ uk ≤ μ ∧ p ≤ hk ∧ hk ≤ 1 ∧
        (0 < uk → ImCk < (μ / uk) ^ w) ∧
        ((mseq k : ℝ) * (1 - Real.exp (-((a + w * Real.log (1 - uk - 1 / (mseq k : ℝ) ^ 2) + Real.log hk) / (mseq k : ℝ)))) ≥ 0 →
          True) ∧
        (let mk : ℝ := (mseq k : ℝ)
         let tk_lo : ℝ := 1 - uk - 1 / mk ^ 2
         0 < tk_lo →
           let Lm : ℝ := a + w * Real.log tk_lo + Real.log hk
           uk < μ ∧
           (uk * (hk + (hk * tk_lo * (1 - Real.exp (-Lm / mk)) - 1 / mk ^ 2) / uk) ≥ 0 → True) ∧
           (hk * tk_lo * (1 - Real.exp (-Lm / mk)) - 1 / mk ^ 2 > 0 →
             0 < uk ∧ hk < 1 ∧
             (let dm : ℝ := (tk_lo * (1 - Real.exp (-Lm / mk)) - 1 / (hk * mk ^ 2)) / uk
              0 < dm ∧
              hk * (1 + dm) ^ (mseq k) + (1 - hk) * (max 0 (1 - hk * dm / (1 - hk))) ^ (mseq k) ≤ ImCk)))) :
    False := by
  set w : ℝ := 1 / J
  have hw0 : 0 < w := by dsimp [w]; positivity
  obtain ⟨hμ1, ho3⟩ := scalar_o3 hp0 hp1 hy0 hy1 hz0 hz1 hJ0 hμ0 ho1a ho1b
  have hApμ := (ho3 μ hμ0 le_rfl).1
  set c0 : ℝ := a + w * Real.log (1 - μ) + Real.log p
  have hc0_pos : 0 < c0 := by
    have h1μ : 0 < (1 - μ) / μ := div_pos (sub_pos.mpr hμ1) hμ0
    dsimp [c0]; nlinarith
  let mseq : ℕ → ℕ := fun k => Mbase + k
  have hm_ge2 : ∀ k, 2 ≤ mseq k := fun k => by dsimp [mseq]; omega
  choose useq hseq Imseq hspec using hex
  have hmem : ∀ k : ℕ, (useq k, hseq k) ∈ Set.Icc (0 : ℝ) μ ×ˢ Set.Icc p 1 :=
    fun k => ⟨⟨(hspec k).1, (hspec k).2.1⟩, ⟨(hspec k).2.2.1, (hspec k).2.2.2.1⟩⟩
  obtain ⟨⟨u0, h0⟩, ⟨⟨hu0_nn, hu0_le⟩, ⟨hh0_ge, hh0_le⟩⟩, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_Icc.prod isCompact_Icc).isSeqCompact hmem
  have hu_tend : Filter.Tendsto (fun n => useq (φ n)) Filter.atTop (nhds u0) :=
    (continuous_fst.continuousAt.tendsto.comp hφ_tend)
  have hh_tend : Filter.Tendsto (fun n => hseq (φ n)) Filter.atTop (nhds h0) :=
    (continuous_snd.continuousAt.tendsto.comp hφ_tend)
  have hm_tend : Filter.Tendsto (fun n => (mseq (φ n) : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt B
    refine Filter.eventually_atTop.mpr ⟨K, fun n hn => ?_⟩
    have h1 : K ≤ φ n := le_trans hn (hφ_mono.id_le n)
    have h2nat : K ≤ mseq (φ n) := by dsimp [mseq]; omega
    have h2 : (K : ℝ) ≤ (mseq (φ n) : ℝ) := by exact_mod_cast h2nat
    linarith only [hK, h2]
  set c1 : ℝ := p * (1 - μ) * c0 / 16
  have hc1_pos : 0 < c1 := by dsimp [c1]; have : 0 < 1 - μ := sub_pos.mpr hμ1; positivity
  have hev_large : ∀ᶠ n in Filter.atTop,
      let mk : ℕ := mseq (φ n)
      let mkR : ℝ := (mk : ℝ)
      let tk_lo : ℝ := 1 - useq (φ n) - 1 / mkR ^ 2
      let Lm : ℝ := a + w * Real.log tk_lo + Real.log (hseq (φ n))
      0 < tk_lo ∧
      c0 / 2 ≤ Lm ∧ Lm ≤ a ∧
      c1 / mkR ≤ hseq (φ n) * tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / mkR ^ 2 ∧
      0 < useq (φ n) ∧ hseq (φ n) < 1 := by
    have hinv_zero : Filter.Tendsto (fun n => 1 / (mseq (φ n) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hm_tend
    have hinv2_zero : Filter.Tendsto (fun n => 1 / (mseq (φ n) : ℝ) ^ 2) Filter.atTop (nhds 0) := by
      have := hinv_zero.mul hinv_zero
      simpa [sq, mul_zero] using this
    have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
    have hδ_pos : 0 < (1 - μ) * (1 - Real.exp (-c0 / (2 * w))) :=
      mul_pos h1μ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc0_pos) (by positivity))))
    have hM_ev : ∀ᶠ n in Filter.atTop,
        1 / (mseq (φ n) : ℝ) ^ 2 ≤ (1 - μ) / 2 ∧
        1 / (mseq (φ n) : ℝ) ^ 2 ≤ (1 - μ) * (1 - Real.exp (-c0 / (2 * w))) ∧
        (a + 1) ^ 2 / (mseq (φ n) : ℝ) ≤ c0 / 4 ∧
        1 / (mseq (φ n) : ℝ) ≤ c1 := by
      refine ((hinv2_zero.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (1 - μ) / 2))).and
        ((hinv2_zero.eventually (ge_mem_nhds hδ_pos)).and
        (((tendsto_const_nhds (x := (a + 1) ^ 2).div_atTop hm_tend).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c0 / 4))).and
        (hinv_zero.eventually (ge_mem_nhds hc1_pos)))))
    filter_upwards [hM_ev] with n ⟨h1, h2, h3, h4⟩
    set mk : ℕ := mseq (φ n)
    set mkR : ℝ := (mk : ℝ)
    have hmk_pos : 0 < mkR := by dsimp [mkR, mk, mseq]; exact_mod_cast (by omega : 0 < Mbase + φ n)
    set uk : ℝ := useq (φ n)
    set hk : ℝ := hseq (φ n)
    set tk_lo : ℝ := 1 - uk - 1 / mkR ^ 2
    set Lm : ℝ := a + w * Real.log tk_lo + Real.log hk
    have huk_le : uk ≤ μ := (hspec (φ n)).2.1
    have hhk_ge : p ≤ hk := (hspec (φ n)).2.2.1
    have hhk_le : hk ≤ 1 := (hspec (φ n)).2.2.2.1
    have htk_ge_half : (1 - μ) / 2 ≤ tk_lo := by dsimp [tk_lo]; linarith only [huk_le, h1]
    have htk_pos : 0 < tk_lo := by linarith only [h1μ, htk_ge_half]
    have htk_ge_exp : (1 - μ) * Real.exp (-c0 / (2 * w)) ≤ tk_lo := by dsimp [tk_lo]; linarith only [huk_le, h2]
    have hLm_ge : c0 / 2 ≤ Lm := by
      have hlog_t : Real.log (1 - μ) - c0 / (2 * w) ≤ Real.log tk_lo := by
        have hlt := Real.log_le_log (mul_pos h1μ (Real.exp_pos _)) htk_ge_exp
        rw [Real.log_mul (ne_of_gt h1μ) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlt
        have hneg : -c0 / (2 * w) = -(c0 / (2 * w)) := neg_div (2 * w) c0
        linarith only [hlt, hneg]
      have hlog_h : Real.log p ≤ Real.log hk := Real.log_le_log hp0 hhk_ge
      have hmul : w * (Real.log (1 - μ) - c0 / (2 * w)) ≤ w * Real.log tk_lo :=
        mul_le_mul_of_nonneg_left hlog_t (le_of_lt hw0)
      have hw_cancel : w * (c0 / (2 * w)) = c0 / 2 := by field_simp [ne_of_gt hw0]
      have hmul' : w * Real.log (1 - μ) - c0 / 2 ≤ w * Real.log tk_lo := by linarith only [hmul, hw_cancel]
      dsimp [Lm, c0] at *; linarith only [hmul', hlog_h]
    have hLm_le : Lm ≤ a := by
      have huk0 : 0 ≤ uk := (hspec (φ n)).1
      have hinv0 : 0 ≤ 1 / mkR ^ 2 := by positivity
      have htk_le1 : tk_lo ≤ 1 := by dsimp [tk_lo]; linarith only [huk0, hinv0]
      have htlog : Real.log tk_lo ≤ 0 := Real.log_nonpos (le_of_lt htk_pos) htk_le1
      have hhk_pos : 0 < hk := lt_of_lt_of_le hp0 hhk_ge
      have hhlog : Real.log hk ≤ 0 := Real.log_nonpos (le_of_lt hhk_pos) hhk_le
      dsimp [Lm]; nlinarith only [hw0, htlog, hhlog]
    have h1m_exp : c0 / (4 * mkR) ≤ 1 - Real.exp (-Lm / mkR) := by
      set x : ℝ := Lm / mkR
      have hx_pos : 0 < x := div_pos (by linarith only [hc0_pos, hLm_ge]) hmk_pos
      have hexp_ge : 1 + x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
      have hinv_le : Real.exp (-x) ≤ 1 / (1 + x) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith only [hx_pos]) hexp_ge
      have hsub_ge : x - x ^ 2 ≤ 1 - Real.exp (-x) := by
        have h1x : 0 < 1 + x := by linarith only [hx_pos]
        have h1s : x / (1 + x) ≤ 1 - Real.exp (-x) := by
          have hrew : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp [ne_of_gt h1x]; ring
          linarith only [hinv_le, hrew]
        have h2s : x - x ^ 2 ≤ x / (1 + x) := by
          rw [le_div_iff₀ h1x]
          have hrew : x - (x - x ^ 2) * (1 + x) = x ^ 3 := by ring
          nlinarith only [hrew, pow_nonneg (le_of_lt hx_pos) 3]
        linarith only [h1s, h2s]
      have hx2_le : x ^ 2 ≤ c0 / (4 * mkR) := by
        have hLm_nn : 0 ≤ Lm := by linarith only [hc0_pos, hLm_ge]
        have hLm_le_a1 : Lm ≤ a + 1 := by linarith only [hLm_le]
        have hLm_sq : Lm ^ 2 ≤ (a + 1) ^ 2 := by nlinarith only [hLm_nn, hLm_le_a1]
        dsimp [x]; rw [div_pow]
        have h3' : (a + 1) ^ 2 / mkR ≤ c0 / 4 := h3
        calc Lm ^ 2 / mkR ^ 2 ≤ (a + 1) ^ 2 / mkR ^ 2 := div_le_div_of_nonneg_right hLm_sq (sq_nonneg mkR)
          _ = ((a + 1) ^ 2 / mkR) / mkR := by ring
          _ ≤ (c0 / 4) / mkR := div_le_div_of_nonneg_right h3' (le_of_lt hmk_pos)
          _ = c0 / (4 * mkR) := by rw [div_div]
      have hx_ge : c0 / (2 * mkR) ≤ x := by
        have h1d := div_le_div_of_nonneg_right hLm_ge (le_of_lt hmk_pos)
        rw [div_div] at h1d; exact h1d
      have hrew : -Lm / mkR = -x := by dsimp [x]; ring
      have hhalf : c0 / (2 * mkR) - c0 / (4 * mkR) = c0 / (4 * mkR) := by ring
      rw [hrew]; linarith only [hsub_ge, hx2_le, hx_ge, hhalf]
    have hgap : c1 / mkR ≤ hk * tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / mkR ^ 2 := by
      have hprod : p * ((1 - μ) / 2) * (c0 / (4 * mkR)) ≤ hk * tk_lo * (1 - Real.exp (-Lm / mkR)) := by
        have h1p : p * ((1 - μ) / 2) ≤ hk * tk_lo :=
          mul_le_mul hhk_ge htk_ge_half (by positivity) (le_of_lt (lt_of_lt_of_le hp0 hhk_ge))
        exact mul_le_mul h1p h1m_exp (by positivity) (mul_nonneg (le_of_lt (lt_of_lt_of_le hp0 hhk_ge)) (le_of_lt htk_pos))
      have h2c1 : p * ((1 - μ) / 2) * (c0 / (4 * mkR)) = 2 * c1 / mkR := by dsimp [c1]; ring
      have hinv2 : 1 / mkR ^ 2 ≤ c1 / mkR := by
        have h4' : 1 / mkR ≤ c1 := h4
        rw [sq, div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right h4' (le_of_lt hmk_pos)
      have hsub2 : 2 * c1 / mkR - c1 / mkR = c1 / mkR := by ring
      linarith only [hprod, h2c1, hinv2, hsub2]
    have hgap_pos : 0 < hk * tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / mkR ^ 2 :=
      lt_of_lt_of_le (div_pos hc1_pos hmk_pos) hgap
    have hrest := ((hspec (φ n)).2.2.2.2.2.2 htk_pos).2.2 hgap_pos
    exact ⟨htk_pos, hLm_ge, hLm_le, hgap, hrest.1, hrest.2.1⟩
  rcases eq_or_lt_of_le hu0_nn with rfl | hu0_pos
  ·
    set ℓ : ℕ := Nat.floor w + 1
    have hℓw : w < (ℓ : ℝ) := by dsimp [ℓ]; push_cast; exact Nat.lt_floor_add_one w
    have hconst_pos : 0 < p * (c1 / 2) ^ ℓ / (Nat.factorial ℓ : ℝ) / μ ^ w := by
      have : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
      positivity
    have hu_pow_tend : Filter.Tendsto (fun n => (useq (φ n)) ^ ((ℓ : ℝ) - w)) Filter.atTop (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ => x ^ ((ℓ : ℝ) - w)) 0 :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ (ℓ : ℝ) - w)).continuousAt
      have hcomp := hc.tendsto.comp hu_tend
      rwa [Real.zero_rpow (by linarith : (ℓ : ℝ) - w ≠ 0)] at hcomp
    have hev_small := hu_pow_tend.eventually (gt_mem_nhds hconst_pos)
    have hev_m2ℓ := hm_tend.eventually (Filter.eventually_ge_atTop ((2 * ℓ : ℕ) : ℝ))
    obtain ⟨n, hn_large, hn_small, hn_m2ℓ⟩ := (hev_large.and (hev_small.and hev_m2ℓ)).exists
    rcases hn_large with ⟨htk_pos, _, _, hgap, huk_pos, hhk_lt1⟩
    set mk : ℕ := mseq (φ n)
    set mkR : ℝ := (mk : ℝ)
    have hmk_pos : 0 < mkR := by dsimp [mkR, mk, mseq]; exact_mod_cast (by omega : 0 < Mbase + φ n)
    set uk : ℝ := useq (φ n)
    set hk : ℝ := hseq (φ n)
    set tk_lo : ℝ := 1 - uk - 1 / mkR ^ 2
    set Lm : ℝ := a + w * Real.log tk_lo + Real.log hk
    have hhk_pos : 0 < hk := lt_of_lt_of_le hp0 (hspec (φ n)).2.2.1
    have hgap_pos : 0 < hk * tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / mkR ^ 2 :=
      lt_of_lt_of_le (div_pos hc1_pos hmk_pos) hgap
    have hrest := ((hspec (φ n)).2.2.2.2.2.2 htk_pos).2.2 hgap_pos
    set dm : ℝ := (tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / (hk * mkR ^ 2)) / uk
    have hdm_ge : c1 / (mkR * uk) ≤ dm := by
      have hhk_le1 : hk ≤ 1 := (hspec (φ n)).2.2.2.1
      have hrew : hk * (tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / (hk * mkR ^ 2)) =
          hk * tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / mkR ^ 2 := by field_simp [ne_of_gt hhk_pos]
      have hnum : c1 / mkR ≤ tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / (hk * mkR ^ 2) := by
        have hpos_num : 0 < tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / (hk * mkR ^ 2) := by
          nlinarith only [hgap_pos, hrew, hhk_pos]
        nlinarith only [hgap, hrew, hhk_le1, hpos_num]
      dsimp [dm]
      rw [div_le_div_iff₀ (mul_pos hmk_pos huk_pos) huk_pos]
      have hm := mul_le_mul_of_nonneg_right hnum (le_of_lt (mul_pos hmk_pos huk_pos))
      have hrew2 : c1 / mkR * (mkR * uk) = c1 * uk := by field_simp [ne_of_gt hmk_pos]
      linarith only [hm, hrew2]
    have h2ℓ_nat : 2 * ℓ ≤ mk := Nat.cast_le.mp hn_m2ℓ
    have hbin := one_add_pow_ge_choose_term (x := dm) (le_of_lt hrest.2.2.1) h2ℓ_nat
    have hIm_ge : p * (c1 / 2) ^ ℓ / ((Nat.factorial ℓ : ℝ) * uk ^ ℓ) ≤ Imseq (φ n) := by
      have hterm2_nn : 0 ≤ (1 - hk) * (max 0 (1 - hk * dm / (1 - hk))) ^ mk :=
        mul_nonneg (sub_nonneg.mpr (le_of_lt hhk_lt1)) (pow_nonneg (le_max_left _ _) _)
      have hhk_ge_p : p ≤ hk := (hspec (φ n)).2.2.1
      have hmdm : c1 / (2 * uk) ≤ mkR * dm / 2 := by
        have hm := mul_le_mul_of_nonneg_left hdm_ge (le_of_lt hmk_pos)
        have hrew : mkR * (c1 / (mkR * uk)) = c1 / uk := by field_simp [ne_of_gt hmk_pos, ne_of_gt huk_pos]
        have hhalf : c1 / (2 * uk) = (c1 / uk) / 2 := by ring
        linarith only [hm, hrew, hhalf]
      have hpow_ge : (c1 / 2) ^ ℓ / uk ^ ℓ ≤ (mkR * dm / 2) ^ ℓ := by
        rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) (by rw [div_div]; exact hmdm) ℓ
      have hfac_pos : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
      have hstep1 : p * ((c1 / 2) ^ ℓ / uk ^ ℓ / (Nat.factorial ℓ : ℝ)) ≤ hk * (1 + dm) ^ mk :=
        mul_le_mul hhk_ge_p (le_trans (div_le_div_of_nonneg_right hpow_ge (le_of_lt hfac_pos)) hbin)
          (by positivity) (le_of_lt hhk_pos)
      have hrew_lhs : p * ((c1 / 2) ^ ℓ / uk ^ ℓ / (Nat.factorial ℓ : ℝ)) =
          p * (c1 / 2) ^ ℓ / ((Nat.factorial ℓ : ℝ) * uk ^ ℓ) := by ring
      linarith only [hstep1, hrew_lhs, hterm2_nn, hrest.2.2.2]
    have hIm_lt := (hspec (φ n)).2.2.2.2.1 huk_pos
    have hlt_comb : p * (c1 / 2) ^ ℓ / ((Nat.factorial ℓ : ℝ) * uk ^ ℓ) < (μ / uk) ^ w := lt_of_le_of_lt hIm_ge hIm_lt
    rw [Real.div_rpow (le_of_lt hμ0) (le_of_lt huk_pos)] at hlt_comb
    have hcontr : p * (c1 / 2) ^ ℓ / (Nat.factorial ℓ : ℝ) / μ ^ w < uk ^ ((ℓ : ℝ) - w) := by
      have hrew : uk ^ ((ℓ : ℝ) - w) = uk ^ ℓ / uk ^ w := by
        rw [Real.rpow_sub huk_pos, Real.rpow_natCast]
      rw [hrew, div_lt_div_iff₀ (Real.rpow_pos_of_pos hμ0 w) (Real.rpow_pos_of_pos huk_pos w)]
      have h1 : p * (c1 / 2) ^ ℓ / (Nat.factorial ℓ : ℝ) < μ ^ w / uk ^ w * uk ^ ℓ := by
        have hfac_pos : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
        rw [div_lt_iff₀ hfac_pos]
        have hm := mul_lt_mul_of_pos_right hlt_comb (mul_pos hfac_pos (pow_pos huk_pos ℓ))
        rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hfac_pos (pow_pos huk_pos ℓ)))] at hm
        linarith only [hm]
      have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos huk_pos w)
      have hrhs : μ ^ w / uk ^ w * uk ^ ℓ * uk ^ w = μ ^ w * uk ^ ℓ := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos huk_pos w)]
      linarith only [h2, hrhs]
    linarith only [hcontr, hn_small]
  ·
    set A0 : ℝ := ((1 - u0) / u0) * (a + w * Real.log (1 - u0) + Real.log h0)
    set Ap0 : ℝ := ((1 - u0) / u0) * (a + w * Real.log (1 - u0) + Real.log p)
    have hAp0_pos : 0 < Ap0 := (ho3 u0 hu0_pos hu0_le).1
    have hAp0_le : Ap0 ≤ A0 := by
      have h1u0 : 0 < (1 - u0) / u0 := div_pos (sub_pos.mpr (lt_of_le_of_lt hu0_le hμ1)) hu0_pos
      have hlogp : Real.log p ≤ Real.log h0 := Real.log_le_log hp0 hh0_ge
      dsimp [Ap0, A0]; nlinarith
    have hA0_pos : 0 < A0 := lt_of_lt_of_le hAp0_pos hAp0_le
    set F0 : ℝ := if h0 < 1 then h0 * Real.exp A0 + (1 - h0) * Real.exp (-h0 * A0 / (1 - h0)) else Real.exp A0
    have hF0_gt : (μ / u0) ^ w < F0 :=
      lt_of_lt_of_le (ho3 u0 hu0_pos hu0_le).2 (tilt_F_mono hp0 hp1 hh0_ge hh0_le hAp0_pos hAp0_le)
    set εgap : ℝ := (F0 - (μ / u0) ^ w) / 4
    have hε_pos : 0 < εgap := by dsimp [εgap]; linarith
    have hmdm_tend : Filter.Tendsto (fun n =>
        let mkR : ℝ := (mseq (φ n) : ℝ)
        let tk_lo : ℝ := 1 - useq (φ n) - 1 / mkR ^ 2
        let Lm : ℝ := a + w * Real.log tk_lo + Real.log (hseq (φ n))
        mkR * ((tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / (hseq (φ n) * mkR ^ 2)) / useq (φ n)))
        Filter.atTop (nhds A0) := by
      have hinv_zero : Filter.Tendsto (fun n => 1 / (mseq (φ n) : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hm_tend
      have hinv2_zero : Filter.Tendsto (fun n => 1 / (mseq (φ n) : ℝ) ^ 2) Filter.atTop (nhds 0) := by
        simpa [sq, mul_zero] using hinv_zero.mul hinv_zero
      have htk_tend : Filter.Tendsto (fun n => 1 - useq (φ n) - 1 / (mseq (φ n) : ℝ) ^ 2) Filter.atTop (nhds (1 - u0)) := by
        simpa [sub_zero] using (tendsto_const_nhds.sub hu_tend).sub hinv2_zero
      have h1u0_pos : 0 < 1 - u0 := sub_pos.mpr (lt_of_le_of_lt hu0_le hμ1)
      have hh0_pos : 0 < h0 := lt_of_lt_of_le hp0 hh0_ge
      have hLm_tend : Filter.Tendsto (fun n =>
          a + w * Real.log (1 - useq (φ n) - 1 / (mseq (φ n) : ℝ) ^ 2) + Real.log (hseq (φ n)))
          Filter.atTop (nhds (a + w * Real.log (1 - u0) + Real.log h0)) := by
        have hlt1 := (Real.continuousAt_log (ne_of_gt h1u0_pos)).tendsto.comp htk_tend
        have hlt2 := (Real.continuousAt_log (ne_of_gt hh0_pos)).tendsto.comp hh_tend
        exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hlt1)).add hlt2
      have hm1e_tend : Filter.Tendsto (fun n =>
          let mkR : ℝ := (mseq (φ n) : ℝ)
          let Lm : ℝ := a + w * Real.log (1 - useq (φ n) - 1 / mkR ^ 2) + Real.log (hseq (φ n))
          mkR * (1 - Real.exp (-Lm / mkR)))
          Filter.atTop (nhds (a + w * Real.log (1 - u0) + Real.log h0)) := by
        have hL0_pos : 0 < a + w * Real.log (1 - u0) + Real.log h0 := by
          have h1u0' : 0 < (1 - u0) / u0 := div_pos h1u0_pos hu0_pos
          dsimp [A0] at hA0_pos; nlinarith only [hA0_pos, h1u0']
        exact tendsto_mul_one_sub_exp_div hm_tend hLm_tend hL0_pos
      have hterm2_zero : Filter.Tendsto (fun n => 1 / (hseq (φ n) * (mseq (φ n) : ℝ))) Filter.atTop (nhds 0) := by
        have hprod : Filter.Tendsto (fun n => hseq (φ n) * (mseq (φ n) : ℝ)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.pos_mul_atTop hh0_pos hh_tend hm_tend
        exact tendsto_const_nhds.div_atTop hprod
      have hcomb := ((htk_tend.mul hm1e_tend).sub hterm2_zero).div hu_tend (ne_of_gt hu0_pos)
      have hlim_eq : ((1 - u0) * (a + w * Real.log (1 - u0) + Real.log h0) - 0) / u0 = A0 := by dsimp [A0]; ring
      rw [hlim_eq] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hev_large] with n hlg
      dsimp only
      have hmk_ne : (mseq (φ n) : ℝ) ≠ 0 := ne_of_gt (by dsimp [mseq]; exact_mod_cast (by omega : 0 < Mbase + φ n))
      have hh_ne : hseq (φ n) ≠ 0 := ne_of_gt (lt_of_lt_of_le hp0 (hspec (φ n)).2.2.1)
      have hu_ne : useq (φ n) ≠ 0 := ne_of_gt hlg.2.2.2.2.1
      set m0 : ℝ := (mseq (φ n) : ℝ)
      set tk0 : ℝ := 1 - useq (φ n) - 1 / m0 ^ 2
      set E0 : ℝ := Real.exp (-(a + w * Real.log tk0 + Real.log (hseq (φ n))) / m0)
      change (tk0 * (m0 * (1 - E0)) - 1 / (hseq (φ n) * m0)) / useq (φ n) =
        m0 * ((tk0 * (1 - E0) - 1 / (hseq (φ n) * m0 ^ 2)) / useq (φ n))
      field_simp [hmk_ne, hh_ne, hu_ne]
    have hμu_tend : Filter.Tendsto (fun n => (μ / useq (φ n)) ^ w) Filter.atTop (nhds ((μ / u0) ^ w)) :=
      ((Real.continuousAt_rpow_const (μ / u0) w (Or.inl (ne_of_gt (div_pos hμ0 hu0_pos)))).tendsto.comp
        (tendsto_const_nhds.div hu_tend (ne_of_gt hu0_pos)))
    have hterm1_tend : Filter.Tendsto (fun n =>
        let mk : ℕ := mseq (φ n); let mkR : ℝ := (mk : ℝ)
        let tk_lo : ℝ := 1 - useq (φ n) - 1 / mkR ^ 2
        let Lm : ℝ := a + w * Real.log tk_lo + Real.log (hseq (φ n))
        let dm : ℝ := (tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / (hseq (φ n) * mkR ^ 2)) / useq (φ n)
        hseq (φ n) * (1 + dm) ^ mk) Filter.atTop (nhds (h0 * Real.exp A0)) :=
      hh_tend.mul (tendsto_one_add_pow_of_mul hm_tend hmdm_tend)
    by_cases hh0_lt1 : h0 < 1
    · have hF0_eq : F0 = h0 * Real.exp A0 + (1 - h0) * Real.exp (-h0 * A0 / (1 - h0)) := by simp only [F0, hh0_lt1, ↓reduceIte]
      have h1h0 : 0 < 1 - h0 := sub_pos.mpr hh0_lt1
      have harg_tend : Filter.Tendsto (fun n =>
          let mkR : ℝ := (mseq (φ n) : ℝ)
          let tk_lo : ℝ := 1 - useq (φ n) - 1 / mkR ^ 2
          let Lm : ℝ := a + w * Real.log tk_lo + Real.log (hseq (φ n))
          let dm : ℝ := (tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / (hseq (φ n) * mkR ^ 2)) / useq (φ n)
          mkR * (-hseq (φ n) * dm / (1 - hseq (φ n)))) Filter.atTop (nhds (-h0 * A0 / (1 - h0))) := by
        have h1 := ((hh_tend.neg.mul hmdm_tend).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hh_tend) (ne_of_gt h1h0))
        have hlim : (-h0) * A0 / (1 - h0) = -h0 * A0 / (1 - h0) := by ring
        rw [hlim] at h1
        refine h1.congr' ?_
        filter_upwards [hev_large] with n _
        dsimp only
        set m0 : ℝ := (mseq (φ n) : ℝ)
        set dm0 : ℝ := ((1 - useq (φ n) - 1 / m0 ^ 2) *
          (1 - Real.exp (-(a + w * Real.log (1 - useq (φ n) - 1 / m0 ^ 2) + Real.log (hseq (φ n))) / m0)) -
          1 / (hseq (φ n) * m0 ^ 2)) / useq (φ n)
        change (-hseq (φ n)) * (m0 * dm0) / (1 - hseq (φ n)) = m0 * (-hseq (φ n) * dm0 / (1 - hseq (φ n)))
        ring
      have hterm2_tend : Filter.Tendsto (fun n =>
          let mk : ℕ := mseq (φ n); let mkR : ℝ := (mk : ℝ)
          let tk_lo : ℝ := 1 - useq (φ n) - 1 / mkR ^ 2
          let Lm : ℝ := a + w * Real.log tk_lo + Real.log (hseq (φ n))
          let dm : ℝ := (tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / (hseq (φ n) * mkR ^ 2)) / useq (φ n)
          (1 - hseq (φ n)) * (max 0 (1 - hseq (φ n) * dm / (1 - hseq (φ n)))) ^ mk)
          Filter.atTop (nhds ((1 - h0) * Real.exp (-h0 * A0 / (1 - h0)))) := by
        have hpow2_raw := tendsto_one_add_pow_of_mul hm_tend harg_tend
        have hx_zero : Filter.Tendsto (fun n =>
            let mkR : ℝ := (mseq (φ n) : ℝ)
            let tk_lo : ℝ := 1 - useq (φ n) - 1 / mkR ^ 2
            let Lm : ℝ := a + w * Real.log tk_lo + Real.log (hseq (φ n))
            let dm : ℝ := (tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / (hseq (φ n) * mkR ^ 2)) / useq (φ n)
            (-hseq (φ n)) * dm / (1 - hseq (φ n))) Filter.atTop (nhds 0) := by
          have hmul := harg_tend.mul (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hm_tend)
          rw [mul_zero] at hmul
          refine hmul.congr' ?_
          filter_upwards [hev_large] with n _
          have hne : (mseq (φ n) : ℝ) ≠ 0 := ne_of_gt (by dsimp [mseq]; exact_mod_cast (by omega : 0 < Mbase + φ n))
          field_simp [hne]
        have hpow2 : Filter.Tendsto (fun n =>
            let mk : ℕ := mseq (φ n); let mkR : ℝ := (mk : ℝ)
            let tk_lo : ℝ := 1 - useq (φ n) - 1 / mkR ^ 2
            let Lm : ℝ := a + w * Real.log tk_lo + Real.log (hseq (φ n))
            let dm : ℝ := (tk_lo * (1 - Real.exp (-Lm / mkR)) - 1 / (hseq (φ n) * mkR ^ 2)) / useq (φ n)
            (max 0 (1 - hseq (φ n) * dm / (1 - hseq (φ n)))) ^ mk) Filter.atTop (nhds (Real.exp (-h0 * A0 / (1 - h0)))) := by
          refine hpow2_raw.congr' ?_
          filter_upwards [hx_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
          simp only [Real.dist_eq, sub_zero] at hn
          set m0 : ℝ := (mseq (φ n) : ℝ)
          set dm0 : ℝ := ((1 - useq (φ n) - 1 / m0 ^ 2) *
              (1 - Real.exp (-(a + w * Real.log (1 - useq (φ n) - 1 / m0 ^ 2) + Real.log (hseq (φ n))) / m0)) -
              1 / (hseq (φ n) * m0 ^ 2)) / useq (φ n)
          set x0 : ℝ := (-hseq (φ n)) * dm0 / (1 - hseq (φ n))
          have hxn : |x0| < 1 / 2 := hn
          have hpos : 0 < 1 + x0 := by linarith only [(abs_lt.mp hxn).1]
          have hrew : 1 - hseq (φ n) * dm0 / (1 - hseq (φ n)) = 1 + x0 := by dsimp [x0]; ring
          change (1 + x0) ^ mseq (φ n) = (max 0 (1 - hseq (φ n) * dm0 / (1 - hseq (φ n)))) ^ mseq (φ n)
          rw [hrew, max_eq_right (le_of_lt hpos)]
        exact (tendsto_const_nhds.sub hh_tend).mul hpow2
      have hsum_tend := hterm1_tend.add hterm2_tend
      rw [← hF0_eq] at hsum_tend
      have hε_4 : 4 * εgap = F0 - (μ / u0) ^ w := by dsimp [εgap]; ring
      obtain ⟨n, hn_large, hn_lo, hn_hi⟩ :=
        (hev_large.and ((hsum_tend.eventually (lt_mem_nhds (sub_lt_self F0 hε_pos))).and
          (hμu_tend.eventually (gt_mem_nhds (lt_add_of_pos_right ((μ / u0) ^ w) hε_pos))))).exists
      rcases hn_large with ⟨htk_pos, _, _, hgap, huk_pos, _⟩
      have hgap_pos : 0 < hseq (φ n) * (1 - useq (φ n) - 1 / (mseq (φ n) : ℝ) ^ 2) *
          (1 - Real.exp (-(a + w * Real.log (1 - useq (φ n) - 1 / (mseq (φ n) : ℝ) ^ 2) + Real.log (hseq (φ n))) / (mseq (φ n) : ℝ))) -
          1 / (mseq (φ n) : ℝ) ^ 2 :=
        lt_of_lt_of_le (div_pos hc1_pos (by dsimp [mseq]; exact_mod_cast (by omega : 0 < Mbase + φ n))) hgap
      have hIm_ge := (((hspec (φ n)).2.2.2.2.2.2 htk_pos).2.2 hgap_pos).2.2.2
      have hIm_lt := (hspec (φ n)).2.2.2.2.1 huk_pos
      linarith only [hIm_ge, hIm_lt, hn_lo, hn_hi, hF0_gt, hε_4]
    ·
      have hh0_1 : h0 = 1 := le_antisymm hh0_le (not_lt.mp hh0_lt1)
      have hF0_eq : F0 = Real.exp A0 := by simp only [F0, hh0_lt1, ↓reduceIte]
      rw [hh0_1, one_mul, ← hF0_eq] at hterm1_tend
      have hε_4 : 4 * εgap = F0 - (μ / u0) ^ w := by dsimp [εgap]; ring
      obtain ⟨n, hn_large, hn_lo, hn_hi⟩ :=
        (hev_large.and ((hterm1_tend.eventually (lt_mem_nhds (sub_lt_self F0 hε_pos))).and
          (hμu_tend.eventually (gt_mem_nhds (lt_add_of_pos_right ((μ / u0) ^ w) hε_pos))))).exists
      rcases hn_large with ⟨htk_pos, _, _, hgap, huk_pos, hhk_lt1⟩
      have hgap_pos : 0 < hseq (φ n) * (1 - useq (φ n) - 1 / (mseq (φ n) : ℝ) ^ 2) *
          (1 - Real.exp (-(a + w * Real.log (1 - useq (φ n) - 1 / (mseq (φ n) : ℝ) ^ 2) + Real.log (hseq (φ n))) / (mseq (φ n) : ℝ))) -
          1 / (mseq (φ n) : ℝ) ^ 2 :=
        lt_of_lt_of_le (div_pos hc1_pos (by dsimp [mseq]; exact_mod_cast (by omega : 0 < Mbase + φ n))) hgap
      have hIm_ge := (((hspec (φ n)).2.2.2.2.2.2 htk_pos).2.2 hgap_pos).2.2.2
      have hIm_lt := (hspec (φ n)).2.2.2.2.1 huk_pos
      dsimp only at hIm_ge hn_lo
      set dm1 : ℝ := ((1 - useq (φ n) - 1 / (mseq (φ n) : ℝ) ^ 2) *
          (1 - Real.exp (-(a + w * Real.log (1 - useq (φ n) - 1 / (mseq (φ n) : ℝ) ^ 2) + Real.log (hseq (φ n))) / (mseq (φ n) : ℝ))) -
          1 / (hseq (φ n) * (mseq (φ n) : ℝ) ^ 2)) / useq (φ n)
      have ht2_nn : 0 ≤ (1 - hseq (φ n)) * (max 0 (1 - hseq (φ n) * dm1 / (1 - hseq (φ n)))) ^ mseq (φ n) :=
        mul_nonneg (sub_nonneg.mpr (le_of_lt hhk_lt1)) (pow_nonneg (le_max_left _ _) _)
      have hIm_ge1 : hseq (φ n) * (1 + dm1) ^ mseq (φ n) ≤ Imseq (φ n) := by
        linarith only [hIm_ge, ht2_nn]
      linarith only [hIm_ge1, hIm_lt, hn_lo, hn_hi, hF0_gt, hε_4]


private lemma exists_good_step_cutoff {p y z J a μ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hJ0 : 0 < J) (hμ0 : 0 < μ)
    (ho1a : -Real.log (1 - y) + y * (1 - z) / z < J * (a + Real.log p))
    (ho1b : μ < Real.exp (-(-Real.log y - (1 - z) * (1 - y) + J * divK p z))) :
    ∃ (m0 : ℕ) (hm0 : 2 ≤ m0) (hτ0 : 1 < (m0 : ℝ) * J),
      ∀ (b1 b2 : ℝ), Real.exp (-b1) + Real.exp (-b2) ≤ μ →
      ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (X Y : Finset (Fin N)), X.Nonempty → ∀ (hY : Y.Nonempty),
          (m0 : ℝ) ^ 2 ≤ rowSum c p ((m0 : ℝ) * J) X Y
            (Classical.choose ((simpY_isCompact Y).exists_isMaxOn (simpY_nonempty hY)
              (scoreObj_continuousOn c p ((m0 : ℝ) * J) hm0 hτ0 (X := X) hY))) →
          ∃ v ∈ X,
            ((colorNbhd c X 0 v).Nonempty ∧ (colorNbhd c Y 0 v).Nonempty ∧
              Real.exp (-J * a) * Psi c p ((m0 : ℝ) * J) hm0 hτ0 X Y ≤
                Psi c p ((m0 : ℝ) * J) hm0 hτ0 (colorNbhd c X 0 v) (colorNbhd c Y 0 v)) ∨
            ((colorNbhd c X 1 v).Nonempty ∧
              Real.exp (-b1) * Psi c p ((m0 : ℝ) * J) hm0 hτ0 X Y ≤
                Psi c p ((m0 : ℝ) * J) hm0 hτ0 (colorNbhd c X 1 v) Y) ∨
            ((colorNbhd c X 2 v).Nonempty ∧
              Real.exp (-b2) * Psi c p ((m0 : ℝ) * J) hm0 hτ0 X Y ≤
                Psi c p ((m0 : ℝ) * J) hm0 hτ0 (colorNbhd c X 2 v) Y) := by
  set w : ℝ := 1 / J
  have hw0 : 0 < w := by dsimp [w]; positivity
  obtain ⟨hμ1, ho3⟩ := scalar_o3 hp0 hp1 hy0 hy1 hz0 hz1 hJ0 hμ0 ho1a ho1b
  have hApμ := (ho3 μ hμ0 le_rfl).1
  set c0 : ℝ := a + w * Real.log (1 - μ) + Real.log p
  have hc0_pos : 0 < c0 := by
    have h1μ : 0 < (1 - μ) / μ := div_pos (sub_pos.mpr hμ1) hμ0
    dsimp [c0]; nlinarith
  set Mbase : ℕ := max 2 (Nat.ceil w + 2)
  by_contra hno
  push Not at hno
  let mseq : ℕ → ℕ := fun k => Mbase + k
  have hm_ge2 : ∀ k, 2 ≤ mseq k := fun k => by dsimp [mseq, Mbase]; omega
  have hτ_gt1 : ∀ k, 1 < (mseq k : ℝ) * J := fun k => by
    have hgt : w < (mseq k : ℝ) := by
      have : (Nat.ceil w : ℝ) < (mseq k : ℝ) := by
        exact_mod_cast (by dsimp [mseq, Mbase]; omega : Nat.ceil w < Mbase + k)
      exact lt_of_le_of_lt (Nat.le_ceil w) this
    dsimp [w] at hgt
    have := mul_lt_mul_of_pos_right hgt hJ0
    rwa [one_div_mul_cancel (ne_of_gt hJ0)] at this
  have hex : ∀ k : ℕ, ∃ (uk hk ImCk : ℝ),
      0 ≤ uk ∧ uk ≤ μ ∧ p ≤ hk ∧ hk ≤ 1 ∧
      (0 < uk → ImCk < (μ / uk) ^ w) ∧
      ((mseq k : ℝ) * (1 - Real.exp (-((a + w * Real.log (1 - uk - 1 / (mseq k : ℝ) ^ 2) + Real.log hk) / (mseq k : ℝ)))) ≥ 0 →
        True) ∧
      (let mk : ℝ := (mseq k : ℝ)
       let tk_lo : ℝ := 1 - uk - 1 / mk ^ 2
       0 < tk_lo →
         let Lm : ℝ := a + w * Real.log tk_lo + Real.log hk
         uk < μ ∧
         (uk * (hk + (hk * tk_lo * (1 - Real.exp (-Lm / mk)) - 1 / mk ^ 2) / uk) ≥ 0 → True) ∧
         (hk * tk_lo * (1 - Real.exp (-Lm / mk)) - 1 / mk ^ 2 > 0 →
           0 < uk ∧ hk < 1 ∧
           (let dm : ℝ := (tk_lo * (1 - Real.exp (-Lm / mk)) - 1 / (hk * mk ^ 2)) / uk
            0 < dm ∧
            hk * (1 + dm) ^ (mseq k) + (1 - hk) * (max 0 (1 - hk * dm / (1 - hk))) ^ (mseq k) ≤ ImCk))) := by
    intro k
    obtain ⟨b1, b2, hμ_le, N, c, hsym, X, Y, hX, hY, hTge, hfail⟩ := hno (mseq k) (hm_ge2 k) (hτ_gt1 k)
    set mk : ℕ := mseq k
    set mkR : ℝ := (mk : ℝ)
    set τk : ℝ := mkR * J
    set qk : ℝ := mkR / (mkR - 1)
    set ν := Classical.choose ((simpY_isCompact Y).exists_isMaxOn (simpY_nonempty hY)
      (scoreObj_continuousOn c p τk (hm_ge2 k) (hτ_gt1 k) (X := X) hY))
    have hνspec := Classical.choose_spec ((simpY_isCompact Y).exists_isMaxOn (simpY_nonempty hY)
      (scoreObj_continuousOn c p τk (hm_ge2 k) (hτ_gt1 k) (X := X) hY))
    have hν : ν ∈ simpY Y := hνspec.1
    have hmax : scoreObj c p τk qk X Y ν = Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y := by
      unfold Psi; rw [dite_eq_left ⟨hX, hY⟩]
    set T := rowSum c p τk X Y ν
    set Qs := colPowQ qk Y ν
    have hmk_pos : 0 < mkR := by dsimp [mkR, mk, mseq]; exact_mod_cast (by omega : 0 < Mbase + k)
    have hmk1R : (1 : ℝ) < mkR := by dsimp [mkR]; exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) (hm_ge2 k))
    have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hTge
    have hQs_pos : 0 < Qs := (colPowQ_pos_and_bound (hm_ge2 k) hY hν).1
    have hPsi_pos : 0 < Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y := by
      rw [← hmax]; dsimp [scoreObj]; exact mul_pos hTpos (Real.rpow_pos_of_pos hQs_pos _)
    let ρ : Fin N → ℝ := fun j => (ν j) ^ qk / Qs
    have hρ_sum : ∑ j ∈ Y, ρ j = 1 := by
      dsimp [ρ]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hQs_pos)
    have hρ_nn : ∀ j ∈ Y, 0 ≤ ρ j := fun j hj => div_nonneg (Real.rpow_nonneg (hν.1 j hj) _) (le_of_lt hQs_pos)
    have hpiv_exists : ∃ v ∈ X, 0 < rowExc c p Y ν v ∧ p < ∑ j ∈ colorNbhd c Y 0 v, ρ j := by
      have hsum_pos : 0 < ∑ j ∈ Y, ρ j * (if 0 < ν j then (ν j) ^ (qk - 1) / Qs else 0) := by
        obtain ⟨j0, hj0Y, hj0pos⟩ : ∃ j0 ∈ Y, 0 < ν j0 := by
          by_contra hnone; push Not at hnone
          have h0 : ∑ j ∈ Y, ν j = 0 := Finset.sum_eq_zero fun j hj => le_antisymm (hnone j hj) (hν.1 j hj)
          linarith [hν.2.2]
        have hterm0 : 0 < ρ j0 * (if 0 < ν j0 then (ν j0) ^ (qk - 1) / Qs else 0) := by
          rw [ite_eq_left hj0pos]; dsimp [ρ]; positivity
        exact lt_of_lt_of_le hterm0
          (Finset.single_le_sum (f := fun j => ρ j * (if 0 < ν j then (ν j) ^ (qk - 1) / Qs else 0))
            (fun j hj => by
              by_cases hpos : 0 < ν j
              · rw [ite_eq_left hpos]; exact mul_nonneg (hρ_nn j hj) (div_nonneg (Real.rpow_nonneg (le_of_lt hpos) _) (le_of_lt hQs_pos))
              · rw [ite_eq_right hpos, mul_zero]) hj0Y)
      have hsum_eq : ∑ j ∈ Y, ρ j * (if 0 < ν j then (ν j) ^ (qk - 1) / Qs else 0) =
          ∑ i ∈ X, if 0 < rowExc c p Y ν i then
            ((rowExc c p Y ν i) ^ τk / T) / rowExc c p Y ν i * ((∑ j ∈ colorNbhd c Y 0 i, ρ j) - p)
          else 0 := by
        have h1 : ∀ j ∈ Y, ρ j * (if 0 < ν j then (ν j) ^ (qk - 1) / Qs else 0) =
            ∑ i ∈ X, ρ j * (if 0 < rowExc c p Y ν i then
              ((rowExc c p Y ν i) ^ τk / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i) else 0) := by
          intro j hj
          by_cases hνj : 0 < ν j
          · rw [ite_eq_left hνj, maximizer_fo_opt c p τk (hm_ge2 k) (hτ_gt1 k) hX hY hν hmax hTpos hj hνj, Finset.mul_sum]
          · have hν0 : ν j = 0 := le_antisymm (not_lt.mp hνj) (hν.1 j hj)
            have hρ0 : ρ j = 0 := by
              have hqk_pos : 0 < qk := div_pos (by linarith only [hmk1R]) (by linarith only [hmk1R])
              dsimp [ρ]; rw [hν0, Real.zero_rpow (ne_of_gt hqk_pos), zero_div]
            rw [ite_eq_right hνj, hρ0, zero_mul]
            exact (Finset.sum_eq_zero fun i _ => by rw [zero_mul]).symm
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hxi
        · have hpull : ∑ j ∈ Y, ρ j * ((rowExc c p Y ν i) ^ τk / T * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) =
              ((rowExc c p Y ν i) ^ τk / T) / rowExc c p Y ν i * ∑ j ∈ Y, ρ j * ((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hpull]
          congr 1
          have hsub : colorNbhd c Y 0 i ⊆ Y := Finset.filter_subset _ _
          have hsp : ∑ j ∈ Y, ρ j * ((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) =
              (∑ j ∈ Y, if j ∈ colorNbhd c Y 0 i then ρ j else 0) - p * (∑ j ∈ Y, ρ j) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          rw [hsp, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, hρ_sum, mul_one]
        · simp
      rw [hsum_eq] at hsum_pos
      by_contra hnone; push Not at hnone
      have hle0 : ∑ i ∈ X, (if 0 < rowExc c p Y ν i then
          ((rowExc c p Y ν i) ^ τk / T) / rowExc c p Y ν i * ((∑ j ∈ colorNbhd c Y 0 i, ρ j) - p) else 0) ≤ 0 :=
        Finset.sum_nonpos fun i hi => by
          split_ifs with hxi
          · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hnone i hi hxi))
          · exact le_rfl
      linarith
    obtain ⟨v, hvX, hxv_pos, hv_hp⟩ := hpiv_exists
    set U := colorNbhd c X 0 v
    set V := colorNbhd c Y 0 v
    set C1 := colorNbhd c X 1 v
    set C2 := colorNbhd c X 2 v
    set C := C1 ∪ C2
    let α (S : Finset (Fin N)) : ℝ := ∑ i ∈ S, if 0 < rowExc c p Y ν i then (rowExc c p Y ν i) ^ τk / T else 0
    set uk : ℝ := α C
    set sk : ℝ := α {v}
    set tk : ℝ := α U
    set hk : ℝ := ∑ j ∈ V, ρ j
    have hhk_le1 : hk ≤ 1 := by
      dsimp [hk]; rw [← hρ_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ => hρ_nn j hj)
    have huk_nn : 0 ≤ uk := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    have hXpart : α X = 1 := by
      dsimp [α]
      have hrew : ∀ i ∈ X, (if 0 < rowExc c p Y ν i then (rowExc c p Y ν i) ^ τk / T else 0) =
          (if 0 < rowExc c p Y ν i then (rowExc c p Y ν i) ^ τk else 0) / T := fun i _ => by
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_div]
      have hsum : ∑ i ∈ X, (if 0 < rowExc c p Y ν i then (rowExc c p Y ν i) ^ τk else 0) = T := by
        dsimp [T, rowSum]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hx : 0 < rowExc c p Y ν i
        · rw [ite_eq_left hx, max_eq_right (le_of_lt hx)]
        · rw [ite_eq_right hx, max_eq_left (not_lt.mp hx), Real.zero_rpow (by linarith [hτ_gt1 k])]
      rw [hsum, div_self (ne_of_gt hTpos)]
    have hpart_sum : sk + tk + uk = 1 := by
      have hdisj12 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun w hw1 hw2 => by
        simp only [C1, C2, colorNbhd, Finset.mem_filter] at hw1 hw2
        exact absurd (hw1.2.2.symm.trans hw2.2.2) (by decide)
      have hdisjUC : Disjoint U C := Finset.disjoint_left.mpr fun w hwU hwC => by
        simp only [U, C, C1, C2, Finset.mem_union, colorNbhd, Finset.mem_filter] at hwU hwC
        rcases hwC with h1 | h2
        · exact absurd (hwU.2.2.symm.trans h1.2.2) (by decide)
        · exact absurd (hwU.2.2.symm.trans h2.2.2) (by decide)
      have hv_not : v ∉ U ∪ C := by
        simp [U, C, C1, C2, colorNbhd]
      have hunion : X = insert v (U ∪ C) := by
        ext w; simp only [Finset.mem_insert, Finset.mem_union, U, C, C1, C2, colorNbhd, Finset.mem_filter]
        constructor
        · intro hw
          by_cases hweq : w = v
          · exact Or.inl hweq
          · right
            generalize hcol : c v w = col
            fin_cases col
            · exact Or.inl ⟨hw, hweq, rfl⟩
            · exact Or.inr (Or.inl ⟨hw, hweq, rfl⟩)
            · exact Or.inr (Or.inr ⟨hw, hweq, rfl⟩)
        · rintro (rfl | ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> assumption
      have hsum_all : α X = sk + tk + uk := by
        dsimp [α, sk, tk, uk]
        rw [hunion, Finset.sum_insert hv_not, Finset.sum_union hdisjUC, Finset.sum_singleton]
        ring
      linarith
    have hxv_lt1 : rowExc c p Y ν v ≤ 1 := by
      dsimp [rowExc]
      calc ∑ j ∈ Y, ν j * ((if j ∈ colorNbhd c Y 0 v then (1 : ℝ) else 0) - p)
          ≤ ∑ j ∈ Y, ν j * 1 := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) (hν.1 j hj)
        _ = 1 := by simp [hν.2.2]
    have hsk_le : sk ≤ 1 / mkR ^ 2 := by
      dsimp [sk, α]; rw [Finset.sum_singleton, ite_eq_left hxv_pos]
      have hpow : (rowExc c p Y ν v) ^ τk ≤ 1 := Real.rpow_le_one (le_of_lt hxv_pos) hxv_lt1 (by linarith [hτ_gt1 k])
      exact div_le_div₀ zero_le_one hpow (by positivity) hTge
    have hskx_le : sk / rowExc c p Y ν v ≤ 1 / mkR ^ 2 := by
      dsimp [sk, α]; rw [Finset.sum_singleton, ite_eq_left hxv_pos]
      have hrew : (rowExc c p Y ν v) ^ τk / T / rowExc c p Y ν v = (rowExc c p Y ν v) ^ (τk - 1) / T := by
        rw [div_right_comm, Real.rpow_sub hxv_pos, Real.rpow_one]
      rw [hrew]
      have hpow : (rowExc c p Y ν v) ^ (τk - 1) ≤ 1 := Real.rpow_le_one (le_of_lt hxv_pos) hxv_lt1 (by linarith [hτ_gt1 k])
      exact div_le_div₀ zero_le_one hpow (by positivity) hTge
    have hfailv := hfail v hvX
    have hPsiC1 : Psi c p τk (hm_ge2 k) (hτ_gt1 k) C1 Y < Real.exp (-b1) * Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y := by
      by_cases h1 : C1.Nonempty
      · exact hfailv.2.1 h1
      · unfold Psi; rw [dite_eq_right (fun h => h1 h.1)]; exact mul_pos (Real.exp_pos _) hPsi_pos
    have hPsiC2 : Psi c p τk (hm_ge2 k) (hτ_gt1 k) C2 Y < Real.exp (-b2) * Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y := by
      by_cases h2 : C2.Nonempty
      · exact hfailv.2.2 h2
      · unfold Psi; rw [dite_eq_right (fun h => h2 h.1)]; exact mul_pos (Real.exp_pos _) hPsi_pos
    have hPsiC : Psi c p τk (hm_ge2 k) (hτ_gt1 k) C Y < μ * Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y := by
      have hu := Psi_union_le c p τk (hm_ge2 k) (hτ_gt1 k) C1 C2 Y
      have hmul : (Real.exp (-b1) + Real.exp (-b2)) * Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y ≤
          μ * Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y := mul_le_mul_of_nonneg_right hμ_le (le_of_lt hPsi_pos)
      dsimp [C]; linarith only [hu, hPsiC1, hPsiC2, hmul]
    let DC : Fin N → ℝ := fun j =>
      if 0 < ν j then
        (1 / (uk * ((ν j) ^ (qk - 1) / Qs))) *
          ∑ i ∈ C, if 0 < rowExc c p Y ν i then
            ((rowExc c p Y ν i) ^ τk / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)
          else 0
      else 0
    set ImCk : ℝ := ∑ j ∈ Y, ρ j * (max 0 (DC j)) ^ mk
    have huk_lt_μ : uk < μ := by
      rcases eq_or_lt_of_le huk_nn with huk0 | huk_pos
      · linarith
      · have hCsub : C ⊆ X := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hres := maximizer_restrict c p τk (hm_ge2 k) (hτ_gt1 k) hX hY hν hmax hTpos hCsub Y (Finset.Subset.refl Y) huk_pos
        have havg_DC : ∑ j ∈ Y, ρ j * DC j = 1 := by
          have h1 : ∀ j ∈ Y, ρ j * DC j =
              (1 / uk) * ∑ i ∈ C, if 0 < rowExc c p Y ν i then
                ((rowExc c p Y ν i) ^ τk / T) * (ν j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) else 0 := by
            intro j hj
            by_cases hνj : 0 < ν j
            · dsimp [DC]; rw [ite_eq_left hνj]
              have hqk_gt1 : 1 < qk := by dsimp [qk]; rw [one_lt_div (by linarith only [hmk1R])]; linarith only [hmk1R]
              have hpow_j : ν j * ((ν j) ^ (qk - 1) / Qs) = ρ j := by
                dsimp [ρ]; rw [← mul_div_assoc, ← Real.rpow_one_add' (le_of_lt hνj) (by linarith only [hqk_gt1])]
                congr 2; ring
              rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hxi : 0 < rowExc c p Y ν i
              · simp only [hxi, ↓reduceIte]
                have hyj_ne : (ν j) ^ (qk - 1) / Qs ≠ 0 := div_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hνj _)) (ne_of_gt hQs_pos)
                rw [← hpow_j]; field_simp [ne_of_gt huk_pos, hyj_ne]
              · simp only [hxi, ↓reduceIte, mul_zero]
            · have hν0 : ν j = 0 := le_antisymm (not_lt.mp hνj) (hν.1 j hj)
              have hqk_pos : 0 < qk := div_pos (by linarith only [hmk1R]) (by linarith only [hmk1R])
              have hρ0 : ρ j = 0 := by dsimp [ρ]; rw [hν0, Real.zero_rpow (ne_of_gt hqk_pos), zero_div]
              rw [hρ0, zero_mul]
              have : ∑ i ∈ C, (if 0 < rowExc c p Y ν i then ((rowExc c p Y ν i) ^ τk / T) * (ν j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) else 0) = 0 :=
                Finset.sum_eq_zero fun i _ => by rw [hν0]; split_ifs <;> ring
              rw [this, mul_zero]
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
          have hinner : ∑ i ∈ C, ∑ j ∈ Y, (if 0 < rowExc c p Y ν i then
              ((rowExc c p Y ν i) ^ τk / T) * (ν j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) else 0) = uk := by
            dsimp [uk, α]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hxi : 0 < rowExc c p Y ν i
            · simp only [hxi, ↓reduceIte]
              have hpull : ∑ j ∈ Y, ((rowExc c p Y ν i) ^ τk / T) * (ν j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) =
                  ((rowExc c p Y ν i) ^ τk / T) * (rowExc c p Y ν i / rowExc c p Y ν i) := by
                dsimp [rowExc]; rw [Finset.sum_div, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
              rw [hpull, div_self (ne_of_gt hxi), mul_one]
            · simp only [hxi, ↓reduceIte, Finset.sum_const_zero]
          rw [hinner, one_div_mul_cancel (ne_of_gt huk_pos)]
        have hIm_ge1 : 1 ≤ ImCk := by
          have hconv := (convexOn_posPart_rpow hmk1R).map_sum_le
            (t := Y) (w := ρ) (p := DC) hρ_nn hρ_sum (fun _ _ => Set.mem_univ _)
          simp only [smul_eq_mul, mkR, Real.rpow_natCast] at hconv
          rw [havg_DC, max_eq_right zero_le_one, one_pow] at hconv
          exact hconv
        have hpow_ge1 : 1 ≤ ImCk ^ (τk / mkR) := Real.one_le_rpow hIm_ge1 (by positivity)
        have hle1 : uk * Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y ≤ Psi c p τk (hm_ge2 k) (hτ_gt1 k) C Y := by
          have h1 : uk * 1 * Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y ≤ uk * ImCk ^ (τk / mkR) * Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge1 (le_of_lt huk_pos)) (le_of_lt hPsi_pos)
          linarith only [h1, hres]
        have hlt_tot : uk * Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y < μ * Psi c p τk (hm_ge2 k) (hτ_gt1 k) X Y :=
          lt_of_le_of_lt hle1 hPsiC
        exact lt_of_mul_lt_mul_right hlt_tot (le_of_lt hPsi_pos)
    have hIm_lt : 0 < uk → ImCk < (μ / uk) ^ w := fun huk_pos => by
      have hCsub : C ⊆ X := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hres := maximizer_restrict c p τk (hm_ge2 k) (hτ_gt1 k) hX hY hν hmax hTpos hCsub Y (Finset.Subset.refl Y) huk_pos
      have hlt1 : uk * ImCk ^ (τk / mkR) < μ :=
        lt_of_mul_lt_mul_right (lt_of_le_of_lt hres hPsiC) (le_of_lt hPsi_pos)
      have hlt2 : ImCk ^ J < μ / uk := by
        have hτm : τk / mkR = J := by dsimp [τk]; exact mul_div_cancel_left₀ J (ne_of_gt hmk_pos)
        rw [hτm] at hlt1
        exact (lt_div_iff₀ huk_pos).mpr (by linarith)
      have hIm_nn : 0 ≤ ImCk := Finset.sum_nonneg fun j hj => mul_nonneg (hρ_nn j hj) (pow_nonneg (le_max_left _ _) _)
      have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg hIm_nn J) hlt2 hw0
      rw [← Real.rpow_mul hIm_nn, show J * w = 1 by dsimp [w]; exact mul_one_div_cancel (ne_of_gt hJ0), Real.rpow_one] at hrp
      exact hrp
    refine ⟨uk, hk, ImCk, huk_nn, le_of_lt huk_lt_μ, le_of_lt hv_hp, hhk_le1, hIm_lt, fun _ => trivial, ?_⟩
    dsimp only
    intro htk_lo_pos
    refine ⟨huk_lt_μ, fun _ => trivial, ?_⟩
    intro hgap_pos
    have htk_ge : 1 - uk - 1 / mkR ^ 2 ≤ tk := by linarith only [hpart_sum, hsk_le]
    have htk_pos : 0 < tk := lt_of_lt_of_le htk_lo_pos htk_ge
    have hUne : U.Nonempty := by
      by_contra h
      dsimp [tk, α] at htk_pos
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at htk_pos
      exact lt_irrefl 0 htk_pos
    have hVne : V.Nonempty := by
      by_contra h
      dsimp [hk] at hv_hp
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hv_hp
      linarith only [hp0, hv_hp]
    have hfail0 := hfailv.1 hUne hVne
    have hresU := maximizer_restrict c p τk (hm_ge2 k) (hτ_gt1 k) hX hY hν hmax hTpos (Finset.filter_subset _ _) V (Finset.filter_subset _ _) htk_pos
    let DU : Fin N → ℝ := fun j =>
      if 0 < ν j then
        (1 / (tk * ((ν j) ^ (qk - 1) / Qs))) *
          ∑ i ∈ U, if 0 < rowExc c p Y ν i then
            ((rowExc c p Y ν i) ^ τk / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)
          else 0
      else 0
    set ImU : ℝ := ∑ j ∈ V, ρ j * (max 0 (DU j)) ^ mk
    have hImU_lt : ImU < Real.exp (-a) * tk ^ (-w) := by
      have hτm : τk / mkR = J := by dsimp [τk]; exact mul_div_cancel_left₀ J (ne_of_gt hmk_pos)
      rw [hτm] at hresU
      have hlt1 : tk * ImU ^ J < Real.exp (-J * a) :=
        lt_of_mul_lt_mul_right (lt_of_le_of_lt hresU hfail0) (le_of_lt hPsi_pos)
      have hlt2 : ImU ^ J < Real.exp (-J * a) / tk := (lt_div_iff₀ htk_pos).mpr (by linarith)
      have hImU_nn : 0 ≤ ImU := Finset.sum_nonneg fun j hj => mul_nonneg (hρ_nn j (Finset.filter_subset _ _ hj)) (pow_nonneg (le_max_left _ _) _)
      have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg hImU_nn J) hlt2 hw0
      rw [← Real.rpow_mul hImU_nn, show J * w = 1 by dsimp [w]; exact mul_one_div_cancel (ne_of_gt hJ0), Real.rpow_one,
        Real.div_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt htk_pos), ← Real.exp_mul,
        show -J * a * w = -a by dsimp [w]; field_simp [ne_of_gt hJ0],
        div_eq_mul_inv, ← Real.rpow_neg (le_of_lt htk_pos)] at hrp
      exact hrp
    have hV_DU_lt : ∑ j ∈ V, ρ j * DU j ≤ hk * Real.exp (-(a + w * Real.log (1 - uk - 1 / mkR ^ 2) + Real.log hk) / mkR) := by
      have hconj : Real.HolderConjugate mkR qk := by
        refine Real.holderConjugate_iff.mpr ⟨hmk1R, ?_⟩
        dsimp [qk]; field_simp [ne_of_gt hmk_pos, ne_of_gt (by linarith only [hmk1R] : (0 : ℝ) < mkR - 1)]; ring
      have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := V)
        (f := fun j => (ρ j) ^ (1 / mkR) * max 0 (DU j))
        (g := fun j => (ρ j) ^ (1 / qk))
        hconj
        (fun j hj => mul_nonneg (Real.rpow_nonneg (hρ_nn j (Finset.filter_subset _ _ hj)) _) (le_max_left _ _))
        (fun j hj => Real.rpow_nonneg (hρ_nn j (Finset.filter_subset _ _ hj)) _)
      have hlhs : ∑ j ∈ V, ρ j * DU j ≤ ∑ j ∈ V, ((ρ j) ^ (1 / mkR) * max 0 (DU j)) * (ρ j) ^ (1 / qk) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hρj := hρ_nn j (Finset.filter_subset _ _ hj)
        have hmul_ρ : (ρ j) ^ (1 / mkR) * (ρ j) ^ (1 / qk) = ρ j := by
          rcases eq_or_lt_of_le hρj with h0 | hp
          · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
          · rw [← Real.rpow_add hp, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
        calc ρ j * DU j ≤ ρ j * max 0 (DU j) := mul_le_mul_of_nonneg_left (le_max_right _ _) hρj
          _ = ((ρ j) ^ (1 / mkR) * max 0 (DU j)) * (ρ j) ^ (1 / qk) := by (conv_lhs => rw [← hmul_ρ]); ring
      have hrhs1 : ∑ j ∈ V, ((ρ j) ^ (1 / mkR) * max 0 (DU j)) ^ mkR = ImU := by
        dsimp [ImU]; refine Finset.sum_congr rfl fun j hj => ?_
        have hρj := hρ_nn j (Finset.filter_subset _ _ hj)
        rw [Real.mul_rpow (Real.rpow_nonneg hρj _) (le_max_left _ _), ← Real.rpow_mul hρj,
          one_div_mul_cancel (ne_of_gt hmk_pos), Real.rpow_one, Real.rpow_natCast]
      have hrhs2 : ∑ j ∈ V, ((ρ j) ^ (1 / qk)) ^ qk = hk := by
        dsimp [hk]; refine Finset.sum_congr rfl fun j hj => ?_
        have hρj := hρ_nn j (Finset.filter_subset _ _ hj)
        rw [← Real.rpow_mul hρj, one_div_mul_cancel (by dsimp [qk]; positivity), Real.rpow_one]
      rw [hrhs1, hrhs2] at hhold
      have hhk_pos : 0 < hk := lt_trans hp0 hv_hp
      have hImU_nn : 0 ≤ ImU := Finset.sum_nonneg fun j hj => mul_nonneg (hρ_nn j (Finset.filter_subset _ _ hj)) (pow_nonneg (le_max_left _ _) _)
      have hpow_le : ImU ^ (1 / mkR) * hk ^ (1 / qk) ≤ (Real.exp (-a) * tk ^ (-w)) ^ (1 / mkR) * hk ^ (1 / qk) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hImU_nn (le_of_lt hImU_lt) (by positivity)) (Real.rpow_nonneg (le_of_lt hhk_pos) _)
      have hrew : (Real.exp (-a) * tk ^ (-w)) ^ (1 / mkR) * hk ^ (1 / qk) =
          hk * Real.exp (-(a + w * Real.log tk + Real.log hk) / mkR) := by
        have h1q : 1 / qk = 1 - 1 / mkR := by rw [one_div, one_div]; linarith only [hconj.inv_add_inv_eq_one]
        rw [Real.mul_rpow (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt htk_pos) _),
          ← Real.exp_mul, ← Real.rpow_mul (le_of_lt htk_pos), h1q, Real.rpow_sub hhk_pos,
          Real.rpow_one, Real.rpow_def_of_pos htk_pos, Real.rpow_def_of_pos hhk_pos]
        have hexp_inv : hk / Real.exp (Real.log hk * (1 / mkR)) = hk * Real.exp (-(Real.log hk * (1 / mkR))) := by
          rw [div_eq_mul_inv, ← Real.exp_neg]
        rw [hexp_inv, mul_comm hk (Real.exp _), ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, mul_comm _ hk]
        congr 2; ring
      have hlog_mono : Real.exp (-(a + w * Real.log tk + Real.log hk) / mkR) ≤
          Real.exp (-(a + w * Real.log (1 - uk - 1 / mkR ^ 2) + Real.log hk) / mkR) := by
        apply Real.exp_le_exp.mpr
        have hlg := Real.log_le_log htk_lo_pos htk_ge
        have hwlg : w * Real.log (1 - uk - 1 / mkR ^ 2) ≤ w * Real.log tk := mul_le_mul_of_nonneg_left hlg (le_of_lt hw0)
        exact div_le_div_of_nonneg_right (by linarith only [hwlg]) (le_of_lt hmk_pos)
      have hfin := mul_le_mul_of_nonneg_left hlog_mono (le_of_lt hhk_pos)
      linarith only [hlhs, hhold, hpow_le, hrew, hfin]
    have hV_id : sk * (∑ j ∈ V, ρ j * (if 0 < ν j then (1 / (sk * ((ν j) ^ (qk - 1) / Qs))) * (((rowExc c p Y ν v) ^ τk / T) * ((1 - p) / rowExc c p Y ν v)) else 0)) +
        tk * (∑ j ∈ V, ρ j * DU j) + (if 0 < uk then uk * (∑ j ∈ V, ρ j * DC j) else 0) = hk := by
      have hpt : ∀ j ∈ V,
          sk * (ρ j * (if 0 < ν j then (1 / (sk * ((ν j) ^ (qk - 1) / Qs))) * (((rowExc c p Y ν v) ^ τk / T) * ((1 - p) / rowExc c p Y ν v)) else 0)) +
          tk * (ρ j * DU j) + (if 0 < uk then uk * (ρ j * DC j) else 0) = ρ j := by
        intro j hjV
        have hjY : j ∈ Y := Finset.filter_subset _ _ hjV
        by_cases hνj : 0 < ν j
        · have hfo := maximizer_fo_opt c p τk (hm_ge2 k) (hτ_gt1 k) hX hY hν hmax hTpos hjY hνj
          have hdisjUC : Disjoint U C := Finset.disjoint_left.mpr fun w hwU hwC => by
            simp only [U, C, C1, C2, Finset.mem_union, colorNbhd, Finset.mem_filter] at hwU hwC
            rcases hwC with h1 | h2
            · exact absurd (hwU.2.2.symm.trans h1.2.2) (by decide)
            · exact absurd (hwU.2.2.symm.trans h2.2.2) (by decide)
          have hv_not : v ∉ U ∪ C := by simp [U, C, C1, C2, colorNbhd]
          have hunion : X = insert v (U ∪ C) := by
            ext w; simp only [Finset.mem_insert, Finset.mem_union, U, C, C1, C2, colorNbhd, Finset.mem_filter]
            constructor
            · intro hw
              by_cases hweq : w = v
              · exact Or.inl hweq
              · right
                generalize hcol : c v w = col
                fin_cases col
                · exact Or.inl ⟨hw, hweq, rfl⟩
                · exact Or.inr (Or.inl ⟨hw, hweq, rfl⟩)
                · exact Or.inr (Or.inr ⟨hw, hweq, rfl⟩)
            · rintro (rfl | ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> assumption
          dsimp only at hfo
          have hjV' : j ∈ colorNbhd c Y 0 v := hjV
          have hT_rew : rowSum c p τk (insert v (U ∪ C)) Y ν = T := by dsimp [T]; rw [← hunion]
          rw [hunion, Finset.sum_insert hv_not, Finset.sum_union hdisjUC, ite_eq_left hxv_pos, ite_eq_left hjV', hT_rew] at hfo
          have hsk_pos : 0 < sk := by dsimp [sk, α]; rw [Finset.sum_singleton, ite_eq_left hxv_pos]; positivity
          have hyj_ne : (ν j) ^ (qk - 1) / Qs ≠ 0 := div_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hνj _)) (ne_of_gt hQs_pos)
          have hρ_eq : ρ j = ν j * ((ν j) ^ (qk - 1) / Qs) := by
            dsimp [ρ]
            have : (ν j) ^ qk = ν j * (ν j) ^ (qk - 1) := by
              have hqk_gt1 : 1 < qk := by dsimp [qk]; rw [one_lt_div (by linarith only [hmk1R])]; linarith only [hmk1R]
              rw [← Real.rpow_one_add' (le_of_lt hνj) (by linarith only [hqk_gt1])]
              congr 1; ring
            rw [this, mul_div_assoc]
          have hCterm : (if 0 < uk then uk * (ρ j * DC j) else 0) =
              ν j * (∑ i ∈ C, if 0 < rowExc c p Y ν i then ((rowExc c p Y ν i) ^ τk / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i) else 0) := by
            by_cases huk : 0 < uk
            · rw [ite_eq_left huk]; dsimp [DC]; rw [ite_eq_left hνj, hρ_eq]
              set Sc : ℝ := ∑ i ∈ C, if 0 < rowExc c p Y ν i then ((rowExc c p Y ν i) ^ τk / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i) else 0
              field_simp [ne_of_gt huk, hyj_ne]
            · rw [ite_eq_right huk]
              have huk0 : uk = 0 := le_antisymm (not_lt.mp huk) huk_nn
              dsimp [uk, α] at huk0
              have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> positivity)).mp huk0
              symm; apply mul_eq_zero_of_right; apply Finset.sum_eq_zero; intro i hi
              by_cases hxi : 0 < rowExc c p Y ν i
              · simp only [hxi, ↓reduceIte]
                have := hall0 i hi; rw [ite_eq_left hxi] at this
                have hpos : 0 < (rowExc c p Y ν i) ^ τk / T := by positivity
                linarith only [this, hpos]
              · simp only [hxi, ↓reduceIte]
          rw [ite_eq_left hνj, hCterm]; dsimp [DU]; rw [ite_eq_left hνj]
          have hs_term : sk * (ρ j * (1 / (sk * ((ν j) ^ (qk - 1) / Qs)) * ((rowExc c p Y ν v) ^ τk / T * ((1 - p) / rowExc c p Y ν v)))) =
              ν j * ((rowExc c p Y ν v) ^ τk / T * ((1 - p) / rowExc c p Y ν v)) := by
            rw [hρ_eq]; field_simp [ne_of_gt hsk_pos, hyj_ne]
          set Su : ℝ := ∑ i ∈ U, if 0 < rowExc c p Y ν i then
              ((rowExc c p Y ν i) ^ τk / T) * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)
            else 0
          have ht_term : tk * (ρ j * (1 / (tk * ((ν j) ^ (qk - 1) / Qs)) * Su)) = ν j * Su := by
            rw [hρ_eq]; field_simp [ne_of_gt htk_pos, hyj_ne]
          rw [hs_term, ht_term, ← mul_add, ← mul_add, add_assoc, ← hfo]
          exact hρ_eq.symm
        · have hν0 : ν j = 0 := le_antisymm (not_lt.mp hνj) (hν.1 j hjY)
          have hqk_pos : 0 < qk := div_pos hmk_pos (by linarith only [hmk1R])
          have hρ0 : ρ j = 0 := by dsimp [ρ]; rw [hν0, Real.zero_rpow (ne_of_gt hqk_pos), zero_div]
          rw [hρ0]; split_ifs <;> ring
      have hsum := Finset.sum_congr rfl hpt
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      by_cases huk : 0 < uk
      · simp only [ite_eq_left huk, ← Finset.mul_sum] at hsum ⊢; exact hsum
      · simp only [ite_eq_right huk, Finset.sum_const_zero] at hsum ⊢; exact hsum
    have hpiv_V_le : sk * (∑ j ∈ V, ρ j * (if 0 < ν j then (1 / (sk * ((ν j) ^ (qk - 1) / Qs))) * (((rowExc c p Y ν v) ^ τk / T) * ((1 - p) / rowExc c p Y ν v)) else 0)) ≤ 1 / mkR ^ 2 := by
      have hsk_pos : 0 < sk := by dsimp [sk, α]; rw [Finset.sum_singleton, ite_eq_left hxv_pos]; positivity
      have hterm : ∀ j ∈ V, sk * (ρ j * (if 0 < ν j then (1 / (sk * ((ν j) ^ (qk - 1) / Qs))) * (((rowExc c p Y ν v) ^ τk / T) * ((1 - p) / rowExc c p Y ν v)) else 0)) =
          ν j * (sk / rowExc c p Y ν v) * (1 - p) := by
        intro j hjV
        have hjY := Finset.filter_subset _ _ hjV
        by_cases hνj : 0 < ν j
        · rw [ite_eq_left hνj]
          have hρ_eq : ρ j = ν j * ((ν j) ^ (qk - 1) / Qs) := by
            dsimp [ρ]
            have : (ν j) ^ qk = ν j * (ν j) ^ (qk - 1) := by
              have hqk_gt1 : 1 < qk := by dsimp [qk]; rw [one_lt_div (by linarith only [hmk1R])]; linarith only [hmk1R]
              rw [← Real.rpow_one_add' (le_of_lt hνj) (by linarith only [hqk_gt1])]
              congr 1; ring
            rw [this, mul_div_assoc]
          have hyj_ne : (ν j) ^ (qk - 1) / Qs ≠ 0 := div_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hνj _)) (ne_of_gt hQs_pos)
          have hsk_eq : (rowExc c p Y ν v) ^ τk / T = sk := by dsimp [sk, α]; rw [Finset.sum_singleton, ite_eq_left hxv_pos]
          rw [hsk_eq, hρ_eq]; field_simp [ne_of_gt hsk_pos, hyj_ne, ne_of_gt hxv_pos]
        · have hν0 : ν j = 0 := le_antisymm (not_lt.mp hνj) (hν.1 j hjY)
          have hqk_pos : 0 < qk := div_pos hmk_pos (by linarith only [hmk1R])
          have hρ0 : ρ j = 0 := by dsimp [ρ]; rw [hν0, Real.zero_rpow (ne_of_gt hqk_pos), zero_div]
          rw [hν0, hρ0]; simp
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
      have hνV_le1 : ∑ j ∈ V, ν j ≤ 1 := by
        rw [← hν.2.2]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ => hν.1 j hj)
      have hpull : ∑ j ∈ V, ν j * (sk / rowExc c p Y ν v) * (1 - p) = (∑ j ∈ V, ν j) * ((sk / rowExc c p Y ν v) * (1 - p)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull]
      have h1p_lt1 : 1 - p ≤ 1 := by linarith only [hp0]
      have hskx_nn : 0 ≤ sk / rowExc c p Y ν v := by positivity
      have hfac_le : (sk / rowExc c p Y ν v) * (1 - p) ≤ 1 / mkR ^ 2 := by nlinarith only [hskx_le, h1p_lt1, hskx_nn]
      have hfac_nn : 0 ≤ (sk / rowExc c p Y ν v) * (1 - p) := mul_nonneg hskx_nn (by linarith only [hp1])
      have hνV_nn : 0 ≤ ∑ j ∈ V, ν j := Finset.sum_nonneg fun j hj => hν.1 j (Finset.filter_subset _ _ hj)
      nlinarith only [hνV_le1, hνV_nn, hfac_le, hfac_nn]
    set Lm : ℝ := a + w * Real.log (1 - uk - 1 / mkR ^ 2) + Real.log hk
    have h1m_nn : 0 ≤ 1 - Real.exp (-Lm / mkR) := by
      by_contra hneg; push Not at hneg
      have hprod_np : hk * (1 - uk - 1 / mkR ^ 2) * (1 - Real.exp (-Lm / mkR)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt (lt_trans hp0 hv_hp)) (le_of_lt htk_lo_pos)) (le_of_lt hneg)
      have hinv_pos : 0 < 1 / mkR ^ 2 := by positivity
      linarith only [hgap_pos, hprod_np, hinv_pos]
    have ho7 : uk * hk + (hk * (1 - uk - 1 / mkR ^ 2) * (1 - Real.exp (-Lm / mkR)) - 1 / mkR ^ 2) ≤
        (if 0 < uk then uk * (∑ j ∈ V, ρ j * DC j) else 0) := by
      have h1 : tk * (∑ j ∈ V, ρ j * DU j) ≤ tk * (hk * Real.exp (-Lm / mkR)) :=
        mul_le_mul_of_nonneg_left hV_DU_lt (le_of_lt htk_pos)
      have h2 : hk - tk * hk * Real.exp (-Lm / mkR) - 1 / mkR ^ 2 ≤ (if 0 < uk then uk * (∑ j ∈ V, ρ j * DC j) else 0) := by
        linarith only [hV_id, hpiv_V_le, h1]
      have h3 : 1 - tk = uk + sk := by linarith only [hpart_sum]
      have hhk_pos : 0 < hk := lt_trans hp0 hv_hp
      have h4 : hk * (1 - tk) ≥ hk * uk := by
        have hsk_nn : 0 ≤ sk := by dsimp [sk, α]; rw [Finset.sum_singleton, ite_eq_left hxv_pos]; positivity
        nlinarith only [hhk_pos, h3, hsk_nn]
      have h5 : hk * (1 - uk - 1 / mkR ^ 2) * (1 - Real.exp (-Lm / mkR)) ≤ hk * tk * (1 - Real.exp (-Lm / mkR)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htk_ge (le_of_lt hhk_pos)) h1m_nn
      have hsplit : hk - tk * hk * Real.exp (-Lm / mkR) = hk * (1 - tk) + hk * tk * (1 - Real.exp (-Lm / mkR)) := by ring
      linarith only [h2, h4, h5, hsplit]
    have huk_pos : 0 < uk := by
      by_contra hle
      have huk0 : uk = 0 := le_antisymm (not_lt.mp hle) huk_nn
      rw [ite_eq_right hle, huk0, zero_mul, zero_add] at ho7
      rw [huk0] at hgap_pos
      linarith only [ho7, hgap_pos]
    rw [ite_eq_left huk_pos] at ho7
    have havg_DC : ∑ j ∈ Y, ρ j * DC j = 1 := by
      have h1 : ∀ j ∈ Y, ρ j * DC j =
          (1 / uk) * ∑ i ∈ C, if 0 < rowExc c p Y ν i then
            ((rowExc c p Y ν i) ^ τk / T) * (ν j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) else 0 := by
        intro j hj
        by_cases hνj : 0 < ν j
        · dsimp [DC]; rw [ite_eq_left hνj]
          have hpow_j : ν j * ((ν j) ^ (qk - 1) / Qs) = ρ j := by
            dsimp [ρ]; rw [← mul_div_assoc, ← Real.rpow_one_add' (le_of_lt hνj) (by
              have hqk1 : 1 < mkR / (mkR - 1) := by rw [one_lt_div (by linarith only [hmk1R])]; linarith only [hmk1R]
              dsimp [qk]; linarith only [hqk1])]
            congr 2; ring
          rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hxi : 0 < rowExc c p Y ν i
          · simp only [hxi, ↓reduceIte]
            have hyj_ne : (ν j) ^ (qk - 1) / Qs ≠ 0 := div_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hνj _)) (ne_of_gt hQs_pos)
            rw [← hpow_j]; field_simp [ne_of_gt huk_pos, hyj_ne]
          · simp only [hxi, ↓reduceIte, mul_zero]
        · have hν0 : ν j = 0 := le_antisymm (not_lt.mp hνj) (hν.1 j hj)
          have hqk_pos : 0 < qk := div_pos hmk_pos (by linarith only [hmk1R])
          have hρ0 : ρ j = 0 := by dsimp [ρ]; rw [hν0, Real.zero_rpow (ne_of_gt hqk_pos), zero_div]
          rw [hρ0, zero_mul]
          have : ∑ i ∈ C, (if 0 < rowExc c p Y ν i then ((rowExc c p Y ν i) ^ τk / T) * (ν j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hν0]; split_ifs <;> ring
          rw [this, mul_zero]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∑ i ∈ C, ∑ j ∈ Y, (if 0 < rowExc c p Y ν i then
          ((rowExc c p Y ν i) ^ τk / T) * (ν j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) else 0) = uk := by
        dsimp [uk, α]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hxi : 0 < rowExc c p Y ν i
        · simp only [hxi, ↓reduceIte]
          have hpull : ∑ j ∈ Y, ((rowExc c p Y ν i) ^ τk / T) * (ν j * (((if j ∈ colorNbhd c Y 0 i then (1 : ℝ) else 0) - p) / rowExc c p Y ν i)) =
              ((rowExc c p Y ν i) ^ τk / T) * (rowExc c p Y ν i / rowExc c p Y ν i) := by
            dsimp [rowExc]; rw [Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hpull, div_self (ne_of_gt hxi), mul_one]
        · simp only [hxi, ↓reduceIte, Finset.sum_const_zero]
      rw [hinner, one_div_mul_cancel (ne_of_gt huk_pos)]
    have hhk_lt1 : hk < 1 := by
      by_contra hge
      have hhk1 : hk = 1 := le_antisymm hhk_le1 (not_lt.mp hge)
      have hcomp0 : ∀ j ∈ Y \ V, ρ j = 0 := by
        have hsum_sdiff : ∑ j ∈ Y \ V, ρ j = 0 := by
          have hsd := Finset.sum_sdiff (Finset.filter_subset (fun w => w ≠ v ∧ c v w = 0) Y) (f := ρ)
          change ∑ j ∈ Y \ V, ρ j + hk = ∑ j ∈ Y, ρ j at hsd
          linarith only [hsd, hhk1, hρ_sum]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hρ_nn j (Finset.mem_sdiff.mp hj).1)).mp hsum_sdiff
      have hV_eq1 : ∑ j ∈ V, ρ j * DC j = 1 := by
        have hsd := Finset.sum_sdiff (Finset.filter_subset (fun w => w ≠ v ∧ c v w = 0) Y) (f := fun j => ρ j * DC j)
        have hzero : ∑ j ∈ Y \ V, ρ j * DC j = 0 := Finset.sum_eq_zero fun j hj => by rw [hcomp0 j hj, zero_mul]
        change ∑ j ∈ Y \ V, ρ j * DC j + ∑ j ∈ V, ρ j * DC j = ∑ j ∈ Y, ρ j * DC j at hsd
        linarith only [hsd, hzero, havg_DC]
      rw [hhk1, hV_eq1, mul_one] at ho7
      rw [hhk1] at hgap_pos
      linarith only [ho7, hgap_pos]
    set dm : ℝ := ((1 - uk - 1 / mkR ^ 2) * (1 - Real.exp (-Lm / mkR)) - 1 / (hk * mkR ^ 2)) / uk
    have hhk_pos : 0 < hk := lt_trans hp0 hv_hp
    have hdm_pos : 0 < dm := by
      dsimp [dm]; apply div_pos _ huk_pos
      have hprod : 0 < hk * ((1 - uk - 1 / mkR ^ 2) * (1 - Real.exp (-Lm / mkR)) - 1 / (hk * mkR ^ 2)) := by
        have hrew : hk * ((1 - uk - 1 / mkR ^ 2) * (1 - Real.exp (-Lm / mkR)) - 1 / (hk * mkR ^ 2)) =
            hk * (1 - uk - 1 / mkR ^ 2) * (1 - Real.exp (-Lm / mkR)) - 1 / mkR ^ 2 := by
          field_simp [ne_of_gt hhk_pos]
        rw [hrew]; exact hgap_pos
      exact pos_of_mul_pos_right hprod (le_of_lt hhk_pos)
    refine ⟨huk_pos, hhk_lt1, hdm_pos, ?_⟩
    set δ : ℝ := (∑ j ∈ V, ρ j * DC j) / hk - 1
    have hδ_ge : dm ≤ δ := by
      dsimp [dm, δ]
      rw [div_le_iff₀ huk_pos]
      have h1 : hk * (((∑ j ∈ V, ρ j * DC j) / hk - 1) * uk) = uk * (∑ j ∈ V, ρ j * DC j) - uk * hk := by
        field_simp [ne_of_gt hhk_pos]
      have h2 : hk * ((1 - uk - 1 / mkR ^ 2) * (1 - Real.exp (-Lm / mkR)) - 1 / (hk * mkR ^ 2)) =
          hk * (1 - uk - 1 / mkR ^ 2) * (1 - Real.exp (-Lm / mkR)) - 1 / mkR ^ 2 := by
        field_simp [ne_of_gt hhk_pos]
      have h3 : hk * ((1 - uk - 1 / mkR ^ 2) * (1 - Real.exp (-Lm / mkR)) - 1 / (hk * mkR ^ 2)) ≤
          hk * (((∑ j ∈ V, ρ j * DC j) / hk - 1) * uk) := by
        linarith only [h1, h2, ho7]
      exact le_of_mul_le_mul_left h3 hhk_pos
    have hV_jensen : hk * (1 + δ) ^ mk ≤ ∑ j ∈ V, ρ j * (max 0 (DC j)) ^ mk := by
      have hconv := (convexOn_posPart_rpow hmk1R).map_sum_le
        (t := V) (w := fun j => ρ j / hk) (p := DC)
        (fun j hj => div_nonneg (hρ_nn j (Finset.filter_subset _ _ hj)) (le_of_lt hhk_pos))
        (by rw [← Finset.sum_div]; exact div_self (ne_of_gt hhk_pos))
        (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul, mkR, Real.rpow_natCast] at hconv
      have hsumV : ∑ j ∈ V, ρ j / hk * DC j = 1 + δ := by
        dsimp [δ]
        have h1 : ∑ j ∈ V, ρ j / hk * DC j = (∑ j ∈ V, ρ j * DC j) / hk := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1]; ring
      rw [hsumV, max_eq_right (by linarith only [hdm_pos, hδ_ge])] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt hhk_pos)
      rw [Finset.mul_sum] at hmul
      calc hk * (1 + δ) ^ mk ≤ ∑ j ∈ V, hk * (ρ j / hk * (max 0 (DC j)) ^ mk) := hmul
        _ = ∑ j ∈ V, ρ j * (max 0 (DC j)) ^ mk := Finset.sum_congr rfl fun j _ => by field_simp [ne_of_gt hhk_pos]
    have hcomp_jensen : (1 - hk) * (max 0 (1 - hk * δ / (1 - hk))) ^ mk ≤ ∑ j ∈ Y \ V, ρ j * (max 0 (DC j)) ^ mk := by
      have h1hk : 0 < 1 - hk := sub_pos.mpr hhk_lt1
      have hsum_c : ∑ j ∈ Y \ V, ρ j = 1 - hk := by
        have hsd := Finset.sum_sdiff (Finset.filter_subset (fun w => w ≠ v ∧ c v w = 0) Y) (f := ρ)
        change ∑ j ∈ Y \ V, ρ j + hk = ∑ j ∈ Y, ρ j at hsd
        linarith only [hsd, hρ_sum]
      have hconv := (convexOn_posPart_rpow hmk1R).map_sum_le
        (t := Y \ V) (w := fun j => ρ j / (1 - hk)) (p := DC)
        (fun j hj => div_nonneg (hρ_nn j (Finset.mem_sdiff.mp hj).1) (le_of_lt h1hk))
        (by rw [← Finset.sum_div, hsum_c, div_self (ne_of_gt h1hk)])
        (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul, mkR, Real.rpow_natCast] at hconv
      have hsum_dc_c : ∑ j ∈ Y \ V, ρ j * DC j = 1 - hk * (1 + δ) := by
        have hsd := Finset.sum_sdiff (Finset.filter_subset (fun w => w ≠ v ∧ c v w = 0) Y) (f := fun j => ρ j * DC j)
        have hVval : ∑ j ∈ V, ρ j * DC j = hk * (1 + δ) := by dsimp [δ]; field_simp [ne_of_gt hhk_pos]; ring
        change ∑ j ∈ Y \ V, ρ j * DC j + ∑ j ∈ V, ρ j * DC j = ∑ j ∈ Y, ρ j * DC j at hsd
        linarith only [hsd, hVval, havg_DC]
      have havg_c : ∑ j ∈ Y \ V, ρ j / (1 - hk) * DC j = 1 - hk * δ / (1 - hk) := by
        have hrew : ∑ j ∈ Y \ V, ρ j / (1 - hk) * DC j = (∑ j ∈ Y \ V, ρ j * DC j) / (1 - hk) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrew, hsum_dc_c]; field_simp [ne_of_gt h1hk]; ring
      rw [havg_c] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt h1hk)
      rw [Finset.mul_sum] at hmul
      calc (1 - hk) * (max 0 (1 - hk * δ / (1 - hk))) ^ mk
          ≤ ∑ j ∈ Y \ V, (1 - hk) * (ρ j / (1 - hk) * (max 0 (DC j)) ^ mk) := hmul
        _ = ∑ j ∈ Y \ V, ρ j * (max 0 (DC j)) ^ mk := Finset.sum_congr rfl fun j _ => by field_simp [ne_of_gt h1hk]
    have hsplit_Im : ImCk = (∑ j ∈ Y \ V, ρ j * (max 0 (DC j)) ^ mk) + (∑ j ∈ V, ρ j * (max 0 (DC j)) ^ mk) := by
      dsimp [ImCk, V]; exact (Finset.sum_sdiff (Finset.filter_subset _ Y)).symm
    have hmono := two_part_pow_mono hhk_pos hhk_lt1 (hm_ge2 k) (le_of_lt hdm_pos) hδ_ge
    linarith only [hsplit_Im, hV_jensen, hcomp_jensen, hmono]
  exact one_walk_seq_contradiction hp0 hp1 hy0 hy1 hz0 hz1 hJ0 hμ0 ho1a ho1b (le_max_left _ _) hex

public theorem one_walk_bound_uniform {p y z J a μ f d : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hJ0 : 0 < J) (hμ0 : 0 < μ) (hf0 : 0 < f) (hd0 : 0 < d)
    (ho1a : -Real.log (1 - y) + y * (1 - z) / z < J * (a + Real.log p))
    (ho1b : μ < Real.exp (-(-Real.log y - (1 - z) * (1 - y) + J * divK p z))) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (b1 b2 : ℝ), Real.exp (-b1) + Real.exp (-b2) ≤ μ →
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (X Y : Finset α), X.Nonempty → Y.Nonempty →
          f * (X.card : ℝ) ≤ ((X.filter fun i => (p + d) * (Y.card : ℝ) ≤ ((colorNbhd c Y 0 i).card : ℝ)).card : ℝ) →
          ∃ h0 h1 h2 : ℕ, ∃ X' Y' : Finset α,
            OneWalk c X Y h0 h1 h2 X' Y' ∧
            Real.log X.card + J * Real.log Y.card ≤
              J * a * h0 + b1 * h1 + b2 * h2 + J * Real.log Y'.card + C1 := by
  obtain ⟨m0, hm0, hτ0, hcut_all⟩ := exists_good_step_cutoff hp0 hp1 hy0 hy1 hz0 hz1 hJ0 hμ0 ho1a ho1b
  set τ0 : ℝ := (m0 : ℝ) * J
  set q0 : ℝ := (m0 : ℝ) / ((m0 : ℝ) - 1)
  set C1 : ℝ := max 1 (Real.log ((m0 : ℝ) ^ 2 / (f * d ^ τ0)))
  refine ⟨C1, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro b1 b2 hμ_le
  have hcut := hcut_all b1 b2 hμ_le
  have hfin : ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ u v, c u v = c v u) →
      ∀ (k : ℕ) (X Y : Finset (Fin N)), X.card = k → X.Nonempty → Y.Nonempty →
        0 < Psi c p τ0 hm0 hτ0 X Y →
        ∃ h0 h1 h2 : ℕ, ∃ X' Y' : Finset (Fin N),
          OneWalk c X Y h0 h1 h2 X' Y' ∧
          Psi c p τ0 hm0 hτ0 X Y ≤ (m0 : ℝ) ^ 2 * (Y'.card : ℝ) ^ J * Real.exp (J * a * h0 + b1 * h1 + b2 * h2) := by
    intro N c hsym k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro X Y hcard hX hY hPsi
      set ν := Classical.choose ((simpY_isCompact Y).exists_isMaxOn (simpY_nonempty hY)
        (scoreObj_continuousOn c p τ0 hm0 hτ0 (X := X) hY))
      have hν : ν ∈ simpY Y := (Classical.choose_spec ((simpY_isCompact Y).exists_isMaxOn (simpY_nonempty hY)
        (scoreObj_continuousOn c p τ0 hm0 hτ0 (X := X) hY))).1
      by_cases hT : (m0 : ℝ) ^ 2 ≤ rowSum c p τ0 X Y ν
      · obtain ⟨v, hvX, hstep⟩ := hcut N c hsym X Y hX hY hT
        have hlt_card : ∀ col : Fin 3, (colorNbhd c X col v).card < k := fun col => by
          rw [← hcard]
          apply Finset.card_lt_card
          dsimp [colorNbhd]
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨v, hvX, by simp⟩
        rcases hstep with ⟨hX1, hY1, hret⟩ | ⟨hX1, hret⟩ | ⟨hX1, hret⟩
        · have hPsi1 : 0 < Psi c p τ0 hm0 hτ0 (colorNbhd c X 0 v) (colorNbhd c Y 0 v) :=
            lt_of_lt_of_le (mul_pos (Real.exp_pos _) hPsi) hret
          obtain ⟨h0, h1, h2, X', Y', hw, hbd⟩ := ih _ (hlt_card 0) _ _ rfl hX1 hY1 hPsi1
          refine ⟨h0 + 1, h1, h2, X', Y', OneWalk.step0 hvX hX1 hY1 hw, ?_⟩
          have hmul := mul_le_mul_of_nonneg_left (le_trans hret hbd) (le_of_lt (Real.exp_pos (J * a)))
          have heq1 : Real.exp (J * a) * (Real.exp (-J * a) * Psi c p τ0 hm0 hτ0 X Y) = Psi c p τ0 hm0 hτ0 X Y := by
            rw [← mul_assoc, ← Real.exp_add, show J * a + -J * a = 0 by ring, Real.exp_zero, one_mul]
          have heq2 : Real.exp (J * a) * ((m0 : ℝ) ^ 2 * (Y'.card : ℝ) ^ J * Real.exp (J * a * h0 + b1 * h1 + b2 * h2)) =
              (m0 : ℝ) ^ 2 * (Y'.card : ℝ) ^ J * Real.exp (J * a * ((h0 + 1 : ℕ) : ℝ) + b1 * h1 + b2 * h2) := by
            push_cast; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          linarith
        · have hPsi1 : 0 < Psi c p τ0 hm0 hτ0 (colorNbhd c X 1 v) Y :=
            lt_of_lt_of_le (mul_pos (Real.exp_pos _) hPsi) hret
          obtain ⟨h0, h1, h2, X', Y', hw, hbd⟩ := ih _ (hlt_card 1) _ _ rfl hX1 hY hPsi1
          refine ⟨h0, h1 + 1, h2, X', Y', OneWalk.step1 hvX hX1 hw, ?_⟩
          have hmul := mul_le_mul_of_nonneg_left (le_trans hret hbd) (le_of_lt (Real.exp_pos b1))
          have heq1 : Real.exp b1 * (Real.exp (-b1) * Psi c p τ0 hm0 hτ0 X Y) = Psi c p τ0 hm0 hτ0 X Y := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          have heq2 : Real.exp b1 * ((m0 : ℝ) ^ 2 * (Y'.card : ℝ) ^ J * Real.exp (J * a * h0 + b1 * h1 + b2 * h2)) =
              (m0 : ℝ) ^ 2 * (Y'.card : ℝ) ^ J * Real.exp (J * a * h0 + b1 * ((h1 + 1 : ℕ) : ℝ) + b2 * h2) := by
            push_cast; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          linarith
        · have hPsi1 : 0 < Psi c p τ0 hm0 hτ0 (colorNbhd c X 2 v) Y :=
            lt_of_lt_of_le (mul_pos (Real.exp_pos _) hPsi) hret
          obtain ⟨h0, h1, h2, X', Y', hw, hbd⟩ := ih _ (hlt_card 2) _ _ rfl hX1 hY hPsi1
          refine ⟨h0, h1, h2 + 1, X', Y', OneWalk.step2 hvX hX1 hw, ?_⟩
          have hmul := mul_le_mul_of_nonneg_left (le_trans hret hbd) (le_of_lt (Real.exp_pos b2))
          have heq1 : Real.exp b2 * (Real.exp (-b2) * Psi c p τ0 hm0 hτ0 X Y) = Psi c p τ0 hm0 hτ0 X Y := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          have heq2 : Real.exp b2 * ((m0 : ℝ) ^ 2 * (Y'.card : ℝ) ^ J * Real.exp (J * a * h0 + b1 * h1 + b2 * h2)) =
              (m0 : ℝ) ^ 2 * (Y'.card : ℝ) ^ J * Real.exp (J * a * h0 + b1 * h1 + b2 * ((h2 + 1 : ℕ) : ℝ)) := by
            push_cast; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          linarith
      ·
        push Not at hT
        refine ⟨0, 0, 0, X, Y, OneWalk.nil hX hY, ?_⟩
        simp only [Nat.cast_zero, mul_zero, add_zero, Real.exp_zero, mul_one]
        have hcol := (colPowQ_pos_and_bound hm0 hY hν).2
        have hcol_ub : (colPowQ q0 Y ν) ^ (-τ0 / q0) ≤ (Y.card : ℝ) ^ J := by
          have hYposR : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
          have h1 : ((colPowQ q0 Y ν) ^ (1 / q0)) ^ (-τ0) ≤ ((Y.card : ℝ) ^ (-(1 / (m0 : ℝ)))) ^ (-τ0) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hYposR _) hcol (by linarith)
          rw [← Real.rpow_mul (le_of_lt (colPowQ_pos_and_bound hm0 hY hν).1),
              ← Real.rpow_mul (by exact_mod_cast (Nat.zero_le Y.card))] at h1
          have he1 : 1 / q0 * (-τ0) = -τ0 / q0 := by ring
          have he2 : -(1 / (m0 : ℝ)) * (-τ0) = J := by
            dsimp [τ0]; have hmpos : (0 : ℝ) < m0 := by exact_mod_cast (by omega : 0 < m0)
            field_simp [ne_of_gt hmpos]
          rwa [he1, he2] at h1
        have hPsi_eq : Psi c p τ0 hm0 hτ0 X Y = rowSum c p τ0 X Y ν * (colPowQ q0 Y ν) ^ (-τ0 / q0) := by
          unfold Psi; rw [dite_eq_left ⟨hX, hY⟩]; rfl
        rw [hPsi_eq]
        exact mul_le_mul (le_of_lt hT) hcol_ub (Real.rpow_nonneg (le_of_lt (colPowQ_pos_and_bound hm0 hY hν).1) _) (by positivity)
  intro α _ c hsym X Y hX hY hdeg
  let U := X ∪ Y
  let e : U ≃ Fin U.card := U.equivFin
  let embed : Fin U.card → α := fun i => (e.symm i).1
  have hembed_inj : Function.Injective embed := fun i j hij => e.symm.injective (Subtype.ext hij)
  let cF : Fin U.card → Fin U.card → Fin 3 := fun i j => c (embed i) (embed j)
  have hsymF : ∀ i j, cF i j = cF j i := fun i j => hsym (embed i) (embed j)
  let XF : Finset (Fin U.card) := Finset.univ.filter fun i => embed i ∈ X
  let YF : Finset (Fin U.card) := Finset.univ.filter fun i => embed i ∈ Y
  have hXF_img : XF.image embed = X := by
    ext x; simp only [Finset.mem_image, XF, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨e ⟨x, Finset.mem_union_left Y hx⟩, by simpa [embed] using hx, by simp [embed]⟩
  have hYF_img : YF.image embed = Y := by
    ext x; simp only [Finset.mem_image, YF, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hy; exact ⟨e ⟨x, Finset.mem_union_right X hy⟩, by simpa [embed] using hy, by simp [embed]⟩
  have hXF_card : XF.card = X.card := by rw [← hXF_img, Finset.card_image_of_injective _ hembed_inj]
  have hYF_card : YF.card = Y.card := by rw [← hYF_img, Finset.card_image_of_injective _ hembed_inj]
  have hXF_ne : XF.Nonempty := Finset.card_pos.mp (hXF_card ▸ hX.card_pos)
  have hYF_ne : YF.Nonempty := Finset.card_pos.mp (hYF_card ▸ hY.card_pos)
  let ν0 : Fin U.card → ℝ := fun j => if j ∈ YF then (YF.card : ℝ)⁻¹ else 0
  have hν0_mem : ν0 ∈ simpY YF := by
    refine ⟨fun j hj => by dsimp [ν0]; rw [ite_eq_left hj]; positivity,
      fun j hj => by dsimp [ν0]; rw [ite_eq_right hj], ?_⟩
    dsimp [ν0]; rw [Finset.sum_congr rfl fun j hj => ite_eq_left hj, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hYF_ne.card_pos.ne')
  have hPsi_init : f * (X.card : ℝ) * d ^ τ0 * (Y.card : ℝ) ^ J ≤ Psi cF p τ0 hm0 hτ0 XF YF := by
    have hle := scoreObj_le_Psi cF p τ0 hm0 hτ0 hXF_ne hYF_ne hν0_mem.1 hν0_mem.2.1 (by rw [hν0_mem.2.2]; exact one_pos)
    have hcol0 : (colPowQ q0 YF ν0) ^ (-τ0 / q0) = (Y.card : ℝ) ^ J := by
      dsimp [colPowQ, ν0]
      rw [Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj], Finset.sum_const, nsmul_eq_mul, hYF_card]
      have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
      have hcomb : (Y.card : ℝ) * ((Y.card : ℝ)⁻¹) ^ q0 = (Y.card : ℝ) ^ (1 - q0) := by
        have hm1R : (1 : ℝ) < (m0 : ℝ) := by exact_mod_cast (by omega : 1 < m0)
        have hq0_gt1 : 1 < q0 := by dsimp [q0]; rw [one_lt_div (by linarith only [hm1R])]; linarith only [hm1R]
        have h1q0_ne : (1 : ℝ) + (-q0) ≠ 0 := by linarith only [hq0_gt1]
        rw [Real.inv_rpow (le_of_lt hYc), ← Real.rpow_neg (le_of_lt hYc), ← Real.rpow_one_add' (le_of_lt hYc) h1q0_ne, sub_eq_add_neg]
      rw [hcomb, ← Real.rpow_mul (le_of_lt hYc)]
      congr 1; dsimp [τ0, q0]
      have hmpos : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast (by omega : 0 < m0)
      have hm1R : (1 : ℝ) < (m0 : ℝ) := by exact_mod_cast (by omega : 1 < m0)
      have hm1 : (0 : ℝ) < (m0 : ℝ) - 1 := by linarith only [hm1R]
      field_simp [ne_of_gt hmpos, ne_of_gt hm1]; ring
    set XgoodF := XF.filter fun i => (p + d) * (YF.card : ℝ) ≤ ((colorNbhd cF YF 0 i).card : ℝ)
    have hgood_img : XgoodF.image embed = X.filter fun i => (p + d) * (Y.card : ℝ) ≤ ((colorNbhd c Y 0 i).card : ℝ) := by
      ext x; simp only [Finset.mem_image, XgoodF, XF, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnb_card : ∀ i : Fin U.card, (colorNbhd cF YF 0 i).card = (colorNbhd c Y 0 (embed i)).card := fun i => by
        have himg : (colorNbhd cF YF 0 i).image embed = colorNbhd c Y 0 (embed i) := by
          ext w; simp only [Finset.mem_image, colorNbhd, YF, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, ⟨hjY, hjne, hjc⟩, rfl⟩
            exact ⟨hjY, fun heq => hjne (hembed_inj heq), hjc⟩
          · rintro ⟨hwY, hne, hc⟩
            refine ⟨e ⟨w, Finset.mem_union_right X hwY⟩, ⟨by simpa [embed] using hwY, fun heq => hne (by simpa [embed] using congrArg embed heq), by simpa [cF, embed] using hc⟩, by simp [embed]⟩
        rw [← himg, Finset.card_image_of_injective _ hembed_inj]
      constructor
      · rintro ⟨i, ⟨hiX, hdg⟩, rfl⟩; exact ⟨hiX, by rwa [hYF_card, hnb_card i] at hdg⟩
      · rintro ⟨hxX, hdg⟩
        refine ⟨e ⟨x, Finset.mem_union_left Y hxX⟩, ⟨by simpa [embed] using hxX, ?_⟩, by simp [embed]⟩
        rw [hYF_card, hnb_card]; simpa [embed] using hdg
    have hrow0 : f * (X.card : ℝ) * d ^ τ0 ≤ rowSum cF p τ0 XF YF ν0 := by
      have hsub : ∑ i ∈ XgoodF, (max 0 (rowExc cF p YF ν0 i)) ^ τ0 ≤ rowSum cF p τ0 XF YF ν0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Real.rpow_nonneg (le_max_left _ _) _
      have hge_d : ∀ i ∈ XgoodF, d ^ τ0 ≤ (max 0 (rowExc cF p YF ν0 i)) ^ τ0 := fun i hi => by
        have hdg := (Finset.mem_filter.mp hi).2
        have hYc : (0 : ℝ) < YF.card := by exact_mod_cast hYF_ne.card_pos
        have hexc : rowExc cF p YF ν0 i = ((colorNbhd cF YF 0 i).card : ℝ) / YF.card - p := by
          dsimp [rowExc, ν0]
          have h1 : ∀ j ∈ YF, (if j ∈ YF then (YF.card : ℝ)⁻¹ else 0) * ((if j ∈ colorNbhd cF YF 0 i then (1 : ℝ) else 0) - p) =
              (YF.card : ℝ)⁻¹ * (if j ∈ colorNbhd cF YF 0 i then (1 : ℝ) else 0) - (YF.card : ℝ)⁻¹ * p := fun j hj => by
            rw [ite_eq_left hj]; ring
          have hcard_sum : ∑ j ∈ YF, (if j ∈ colorNbhd cF YF 0 i then (1 : ℝ) else 0) = ((colorNbhd cF YF 0 i).card : ℝ) := by
            have hsub : colorNbhd cF YF 0 i ⊆ YF := Finset.filter_subset _ _
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard_sum]
          field_simp [ne_of_gt hYc]
        have hd_le : d ≤ rowExc cF p YF ν0 i := by
          rw [hexc]; have : p + d ≤ ((colorNbhd cF YF 0 i).card : ℝ) / YF.card := (le_div_iff₀ hYc).mpr hdg; linarith
        exact Real.rpow_le_rpow (le_of_lt hd0) (le_trans hd_le (le_max_right _ _)) (by linarith)
      have hcard_g : f * (X.card : ℝ) ≤ (XgoodF.card : ℝ) := by
        rw [← Finset.card_image_of_injective XgoodF hembed_inj, hgood_img]; exact hdeg
      have hsum_ge : (XgoodF.card : ℝ) * d ^ τ0 ≤ ∑ i ∈ XgoodF, (max 0 (rowExc cF p YF ν0 i)) ^ τ0 := by
        calc (XgoodF.card : ℝ) * d ^ τ0 = ∑ _i ∈ XgoodF, d ^ τ0 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ XgoodF, (max 0 (rowExc cF p YF ν0 i)) ^ τ0 := Finset.sum_le_sum hge_d
      have hstep := mul_le_mul_of_nonneg_right hcard_g (Real.rpow_nonneg (le_of_lt hd0) τ0)
      linarith
    dsimp [scoreObj] at hle; rw [hcol0] at hle
    exact le_trans (mul_le_mul_of_nonneg_right hrow0 (Real.rpow_nonneg (by positivity) J)) hle
  have hPsi_pos : 0 < Psi cF p τ0 hm0 hτ0 XF YF :=
    lt_of_lt_of_le (by have hXc : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
                       have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
                       positivity) hPsi_init
  obtain ⟨h0, h1, h2, XF', YF', hwF, hbd⟩ := hfin U.card cF hsymF XF.card XF YF rfl hXF_ne hYF_ne hPsi_pos
  have hlift : ∀ {A B A' B' : Finset (Fin U.card)} {r0 r1 r2 : ℕ},
      OneWalk cF A B r0 r1 r2 A' B' → OneWalk c (A.image embed) (B.image embed) r0 r1 r2 (A'.image embed) (B'.image embed) := by
    intro A B A' B' r0 r1 r2 hw
    induction hw with
    | nil hA hB => exact OneWalk.nil (hA.image embed) (hB.image embed)
    | @step0 A B A' B' r0 r1 r2 v hv hA1 hB1 _ ih =>
      have himgA : (colorNbhd cF A 0 v).image embed = colorNbhd c (A.image embed) 0 (embed v) := by
        ext w; simp only [Finset.mem_image, colorNbhd, Finset.mem_filter]
        constructor
        · rintro ⟨j, ⟨hj, hjne, hjc⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, fun h => hjne (hembed_inj h), hjc⟩
        · rintro ⟨⟨j, hj, rfl⟩, hne, hc⟩; exact ⟨j, ⟨hj, fun h => hne (congrArg embed h), hc⟩, rfl⟩
      have himgB : (colorNbhd cF B 0 v).image embed = colorNbhd c (B.image embed) 0 (embed v) := by
        ext w; simp only [Finset.mem_image, colorNbhd, Finset.mem_filter]
        constructor
        · rintro ⟨j, ⟨hj, hjne, hjc⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, fun h => hjne (hembed_inj h), hjc⟩
        · rintro ⟨⟨j, hj, rfl⟩, hne, hc⟩; exact ⟨j, ⟨hj, fun h => hne (congrArg embed h), hc⟩, rfl⟩
      rw [himgA, himgB] at ih
      exact OneWalk.step0 (Finset.mem_image_of_mem embed hv) (himgA ▸ hA1.image embed) (himgB ▸ hB1.image embed) ih
    | @step1 A B A' B' r0 r1 r2 v hv hA1 _ ih =>
      have himgA : (colorNbhd cF A 1 v).image embed = colorNbhd c (A.image embed) 1 (embed v) := by
        ext w; simp only [Finset.mem_image, colorNbhd, Finset.mem_filter]
        constructor
        · rintro ⟨j, ⟨hj, hjne, hjc⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, fun h => hjne (hembed_inj h), hjc⟩
        · rintro ⟨⟨j, hj, rfl⟩, hne, hc⟩; exact ⟨j, ⟨hj, fun h => hne (congrArg embed h), hc⟩, rfl⟩
      rw [himgA] at ih
      exact OneWalk.step1 (Finset.mem_image_of_mem embed hv) (himgA ▸ hA1.image embed) ih
    | @step2 A B A' B' r0 r1 r2 v hv hA1 _ ih =>
      have himgA : (colorNbhd cF A 2 v).image embed = colorNbhd c (A.image embed) 2 (embed v) := by
        ext w; simp only [Finset.mem_image, colorNbhd, Finset.mem_filter]
        constructor
        · rintro ⟨j, ⟨hj, hjne, hjc⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, fun h => hjne (hembed_inj h), hjc⟩
        · rintro ⟨⟨j, hj, rfl⟩, hne, hc⟩; exact ⟨j, ⟨hj, fun h => hne (congrArg embed h), hc⟩, rfl⟩
      rw [himgA] at ih
      exact OneWalk.step2 (Finset.mem_image_of_mem embed hv) (himgA ▸ hA1.image embed) ih
  have hw_orig := hlift hwF
  rw [hXF_img, hYF_img] at hw_orig
  refine ⟨h0, h1, h2, XF'.image embed, YF'.image embed, hw_orig, ?_⟩
  have hY'_card : (YF'.image embed).card = YF'.card := Finset.card_image_of_injective YF' hembed_inj
  rw [hY'_card]
  have hY'_ne : YF'.Nonempty := by
    have hne : ∀ {A B A' B' : Finset (Fin U.card)} {r0 r1 r2 : ℕ},
        OneWalk cF A B r0 r1 r2 A' B' → B'.Nonempty := by
      intro A B A' B' r0 r1 r2 hw
      induction hw with
      | nil _ hB => exact hB
      | step0 _ _ _ _ ih => exact ih
      | step1 _ _ _ ih => exact ih
      | step2 _ _ _ ih => exact ih
    exact hne hwF
  have hcomb : f * (X.card : ℝ) * d ^ τ0 * (Y.card : ℝ) ^ J ≤
      (m0 : ℝ) ^ 2 * (YF'.card : ℝ) ^ J * Real.exp (J * a * h0 + b1 * h1 + b2 * h2) :=
    le_trans hPsi_init hbd
  have hXc : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hY'c : (0 : ℝ) < YF'.card := by exact_mod_cast hY'_ne.card_pos
  have hlog := Real.log_le_log (by positivity) hcomb
  have hlogL : Real.log (f * (X.card : ℝ) * d ^ τ0 * (Y.card : ℝ) ^ J) =
      Real.log (f * d ^ τ0) + Real.log X.card + J * Real.log Y.card := by
    have : f * (X.card : ℝ) * d ^ τ0 * (Y.card : ℝ) ^ J = (f * d ^ τ0) * ((X.card : ℝ) * (Y.card : ℝ) ^ J) := by ring
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_mul (ne_of_gt hXc) (by positivity), Real.log_rpow hYc]; ring
  have hlogR : Real.log ((m0 : ℝ) ^ 2 * (YF'.card : ℝ) ^ J * Real.exp (J * a * h0 + b1 * h1 + b2 * h2)) =
      Real.log ((m0 : ℝ) ^ 2) + J * Real.log YF'.card + (J * a * h0 + b1 * h1 + b2 * h2) := by
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hY'c, Real.log_exp]
  have hC1_ge : Real.log ((m0 : ℝ) ^ 2) - Real.log (f * d ^ τ0) ≤ C1 := by
    rw [← Real.log_div (by positivity) (by positivity)]; exact le_max_right _ _
  linarith

public theorem one_walk_bound {p y z J a b1 b2 f d : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hJ0 : 0 < J) (hf0 : 0 < f) (hd0 : 0 < d)
    (ho1a : -Real.log (1 - y) + y * (1 - z) / z < J * (a + Real.log p))
    (ho1b : Real.exp (-b1) + Real.exp (-b2) <
      Real.exp (-(-Real.log y - (1 - z) * (1 - y) + J * divK p z))) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (X Y : Finset α), X.Nonempty → Y.Nonempty →
          f * (X.card : ℝ) ≤ ((X.filter fun i => (p + d) * (Y.card : ℝ) ≤ ((colorNbhd c Y 0 i).card : ℝ)).card : ℝ) →
          ∃ h0 h1 h2 : ℕ, ∃ X' Y' : Finset α,
            OneWalk c X Y h0 h1 h2 X' Y' ∧
            Real.log X.card + J * Real.log Y.card ≤
              J * a * h0 + b1 * h1 + b2 * h2 + J * Real.log Y'.card + C1 := by
  obtain ⟨C1, hC1, hrun⟩ := one_walk_bound_uniform hp0 hp1 hy0 hy1 hz0 hz1 hJ0 (by positivity) hf0 hd0 ho1a ho1b
  exact ⟨C1, hC1, hrun b1 b2 le_rfl⟩

end ThreeColorDiagonalRamseyImpl
