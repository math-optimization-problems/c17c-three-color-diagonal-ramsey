module

public import ThreeColorDiagonalRamseyImpl.Elementary

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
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
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp


namespace ThreeColorDiagonalRamseyImpl


public inductive MultiWalk {α : Type*} [DecidableEq α]
    (c : α → α → Fin 3) (I : Finset (Fin 3)) :
    Finset α → (Fin 3 → Finset α) → (Fin 3 → ℕ) → Finset α → (Fin 3 → Finset α) → Prop
  | nil {X : Finset α} {Y : Fin 3 → Finset α} (hX : X.Nonempty) :
      MultiWalk c I X Y (fun _ => 0) X Y
  | step {X X' : Finset α} {Y Y' : Fin 3 → Finset α} {h : Fin 3 → ℕ} {v : α} {a : Fin 3}
      (hv : v ∈ X)
      (hX1 : (colorNbhd c X a v).Nonempty)
      (hrest : MultiWalk c I (colorNbhd c X a v)
        (if a ∈ I then Function.update Y a (colorNbhd c (Y a) a v) else Y) h X' Y') :
      MultiWalk c I X Y (Function.update h a (h a + 1)) X' Y'

public theorem MultiWalk.invariants {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} {I : Finset (Fin 3)}
    {X X' : Finset α} {Y Y' : Fin 3 → Finset α} {h : Fin 3 → ℕ}
    (hw : MultiWalk c I X Y h X' Y') (hXY : ∀ j ∈ I, X ⊆ Y j) :
    X' ⊆ X ∧ X'.Nonempty ∧ (∀ j ∈ I, X' ⊆ Y' j ∧ Y' j ⊆ Y j ∧ (Y' j).Nonempty) ∧
      (∑ a : Fin 3, h a) + X'.card ≤ X.card := by
  induction hw with
  | @nil X Y hX =>
    refine ⟨Finset.Subset.refl _, hX, fun j hj => ⟨hXY j hj, Finset.Subset.refl _, hX.mono (hXY j hj)⟩, ?_⟩
    simp
  | @step X X' Y Y' h v a hv hX1 hrest ih =>
    have hXY1 : ∀ j ∈ I, colorNbhd c X a v ⊆ (if a ∈ I then Function.update Y a (colorNbhd c (Y a) a v) else Y) j := by
      intro j hj
      split_ifs with haI
      · by_cases hja : j = a
        · subst hja; simp only [Function.update_self]
          exact Finset.filter_subset_filter _ (hXY j hj)
        · simp only [Function.update_of_ne hja]
          exact (Finset.filter_subset _ _).trans (hXY j hj)
      · exact (Finset.filter_subset _ _).trans (hXY j hj)
    obtain ⟨hX'sub, hX'ne, hYinv, hlen⟩ := ih hXY1
    have hX1lt : (colorNbhd c X a v).card + 1 ≤ X.card := by
      have hss : colorNbhd c X a v ⊂ X := by
        unfold colorNbhd
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨v, hv, by simp⟩
      exact Finset.card_lt_card hss
    have hsum_upd : ∑ b : Fin 3, Function.update h a (h a + 1) b = (∑ b : Fin 3, h b) + 1 := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases a <;> simp [Function.update] <;> omega
    refine ⟨hX'sub.trans (Finset.filter_subset _ _), hX'ne, fun j hj => ?_, by omega⟩
    obtain ⟨h1, h2, h3⟩ := hYinv j hj
    refine ⟨h1, ?_, h3⟩
    split_ifs at h2 with haI
    · by_cases hja : j = a
      · subst hja; simp only [Function.update_self] at h2
        exact h2.trans (Finset.filter_subset _ _)
      · simp only [Function.update_of_ne hja] at h2; exact h2
    · exact h2

public theorem MultiWalk.avoids_terminal {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} (hsym : ∀ u v, c u v = c v u) {I : Finset (Fin 3)}
    {X X' : Finset α} {Y Y' : Fin 3 → Finset α} {h : Fin 3 → ℕ}
    (hw : MultiWalk c I X Y h X' Y') (hXY : ∀ j ∈ I, X ⊆ Y j)
    {j : Fin 3} (hj : j ∈ I) {k : Fin 3 → ℕ} (hAj : Avoids c (Y j) k) :
    Avoids c (Y' j) (Function.update k j (k j - h j)) ∧ h j + 2 ≤ k j := by
  revert hXY hAj
  induction hw generalizing k with
  | @nil X Y hX =>
    intro hXY hAj
    have hYj : (Y j).Nonempty := hX.mono (hXY j hj)
    have hupd : Function.update k j (k j - 0) = k := by
      ext b; by_cases hbj : b = j <;> simp [hbj]
    rw [hupd]
    exact ⟨hAj, by have := avoids_ge_two hAj hYj j; omega⟩
  | @step X X' Y Y' h v a hv hX1 hrest ih =>
    intro hXY hAj
    have hXY1 : ∀ m ∈ I, colorNbhd c X a v ⊆ (if a ∈ I then Function.update Y a (colorNbhd c (Y a) a v) else Y) m := by
      intro m hm
      split_ifs with haI
      · by_cases hma : m = a
        · subst hma; simp only [Function.update_self]
          exact Finset.filter_subset_filter _ (hXY m hm)
        · simp only [Function.update_of_ne hma]
          exact (Finset.filter_subset _ _).trans (hXY m hm)
      · exact (Finset.filter_subset _ _).trans (hXY m hm)
    by_cases hja : j = a
    · subst hja
      simp only [hj, ↓reduceIte, Function.update_self] at ih hXY1 ⊢
      have hAj1 : Avoids c (colorNbhd c (Y j) j v) (Function.update k j (k j - 1)) :=
        avoids_colorNbhd hsym hAj (hXY j hj hv) j
      obtain ⟨hA', hle'⟩ := ih hXY1 hAj1
      have hupd : Function.update (Function.update k j (k j - 1)) j
          (Function.update k j (k j - 1) j - h j) =
          Function.update k j (k j - (h j + 1)) := by
        ext b; by_cases hbj : b = j
        · subst hbj; simp only [Function.update_self]; omega
        · simp [Function.update_of_ne hbj]
      rw [hupd] at hA'
      simp only [Function.update_self] at hle'
      exact ⟨hA', by omega⟩
    · have hY1j : (if a ∈ I then Function.update Y a (colorNbhd c (Y a) a v) else Y) j = Y j := by
        split_ifs <;> simp [Function.update_of_ne hja]
      simp only [Function.update_of_ne hja]
      exact ih hXY1 (hY1j ▸ hAj)

private lemma MultiWalk.image_embed {α β : Type*} [DecidableEq α] [DecidableEq β]
    {cA : α → α → Fin 3} {cB : β → β → Fin 3} {I : Finset (Fin 3)}
    (embed : α → β) (hinj : Function.Injective embed)
    (hcol : ∀ u v, cB (embed u) (embed v) = cA u v)
    {X X' : Finset α} {Y Y' : Fin 3 → Finset α} {h : Fin 3 → ℕ}
    (hw : MultiWalk cA I X Y h X' Y') :
    MultiWalk cB I (X.image embed) (fun j => (Y j).image embed) h
      (X'.image embed) (fun j => (Y' j).image embed) := by
  have himg : ∀ (S : Finset α) (a : Fin 3) (v : α),
      (colorNbhd cA S a v).image embed = colorNbhd cB (S.image embed) a (embed v) := by
    intro S a v; ext w
    simp only [Finset.mem_image, colorNbhd, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, hne, hc⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, fun h => hne (hinj h), by rw [hcol, hc]⟩
    · rintro ⟨⟨u, hu, rfl⟩, hne, hc⟩
      exact ⟨u, ⟨hu, fun h => hne (congrArg embed h), by rwa [hcol] at hc⟩, rfl⟩
  induction hw with
  | @nil X Y hX => exact MultiWalk.nil (hX.image embed)
  | @step X X' Y Y' h v a hv hX1 hrest ih =>
    have hYeq : (fun j => ((if a ∈ I then Function.update Y a (colorNbhd cA (Y a) a v) else Y) j).image embed) =
        (if a ∈ I then Function.update (fun j => (Y j).image embed) a
          (colorNbhd cB ((Y a).image embed) a (embed v)) else fun j => (Y j).image embed) := by
      ext j
      split_ifs with haI
      · by_cases hja : j = a
        · subst hja; simp [himg]
        · simp [Function.update_of_ne hja]
      · rfl
    rw [himg, hYeq] at ih
    exact MultiWalk.step (Finset.mem_image_of_mem embed hv) (himg X a v ▸ hX1.image embed) ih


@[expose] public def IsFiniteGram {α : Type*} (G : Finset α) (K : α → α → ℝ) : Prop :=
  ∃ (n : ℕ) (ψ : α → Fin n → ℝ), ∀ v ∈ G, ∀ i ∈ G, K v i = ∑ y : Fin n, ψ v y * ψ i y

public theorem isFiniteGram_one {α : Type*} (G : Finset α) : IsFiniteGram G (fun _ _ => (1 : ℝ)) :=
  ⟨1, fun _ _ => 1, fun _ _ _ _ => by simp⟩

public theorem isFiniteGram_of_finset {α β : Type*} (G : Finset α) (S : Finset β)
    (ψ : α → β → ℝ) {K : α → α → ℝ}
    (hK : ∀ v ∈ G, ∀ i ∈ G, K v i = ∑ y ∈ S, ψ v y * ψ i y) : IsFiniteGram G K := by
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨S.card, fun v idx => ψ v (e.symm idx).1, fun v hv i hi => ?_⟩
  rw [hK v hv i hi, ← Finset.sum_attach S]
  exact (Equiv.sum_comp e.symm (fun x : S => ψ v x.1 * ψ i x.1)).symm

public theorem isFiniteGram_const_mul {α : Type*} {G : Finset α} {K : α → α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hK : IsFiniteGram G K) : IsFiniteGram G (fun v i => c * K v i) := by
  obtain ⟨n, ψ, hψ⟩ := hK
  refine ⟨n, fun v y => Real.sqrt c * ψ v y, fun v hv i hi => ?_⟩
  dsimp only; rw [hψ v hv i hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  calc c * (ψ v y * ψ i y) = (Real.sqrt c * Real.sqrt c) * (ψ v y * ψ i y) := by rw [hsq]
    _ = Real.sqrt c * ψ v y * (Real.sqrt c * ψ i y) := by ring

public theorem isFiniteGram_add {α : Type*} {G : Finset α} {K1 K2 : α → α → ℝ}
    (h1 : IsFiniteGram G K1) (h2 : IsFiniteGram G K2) :
    IsFiniteGram G (fun v i => K1 v i + K2 v i) := by
  obtain ⟨n1, ψ1, hψ1⟩ := h1
  obtain ⟨n2, ψ2, hψ2⟩ := h2
  refine ⟨n1 + n2, fun v y => Fin.addCases (ψ1 v) (ψ2 v) y, fun v hv i hi => ?_⟩
  dsimp only; rw [hψ1 v hv i hi, hψ2 v hv i hi, Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

public theorem isFiniteGram_mul {α : Type*} {G : Finset α} {K1 K2 : α → α → ℝ}
    (h1 : IsFiniteGram G K1) (h2 : IsFiniteGram G K2) :
    IsFiniteGram G (fun v i => K1 v i * K2 v i) := by
  obtain ⟨n1, ψ1, hψ1⟩ := h1
  obtain ⟨n2, ψ2, hψ2⟩ := h2
  refine ⟨n1 * n2, fun v idx => ψ1 v (finProdFinEquiv.symm idx).1 * ψ2 v (finProdFinEquiv.symm idx).2,
    fun v hv i hi => ?_⟩
  dsimp only; rw [hψ1 v hv i hi, hψ2 v hv i hi, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
  refine Finset.sum_congr rfl fun idx _ => by ring

public theorem isFiniteGram_pow {α : Type*} {G : Finset α} {K : α → α → ℝ}
    (hK : IsFiniteGram G K) : ∀ d : ℕ, IsFiniteGram G (fun v i => (K v i) ^ d)
  | 0 => by simpa using isFiniteGram_one G
  | d + 1 => by
    simpa [pow_succ'] using isFiniteGram_mul hK (isFiniteGram_pow hK d)

public theorem isFiniteGram_sum_nonneg {α : Type*} {G : Finset α} {K : α → α → ℝ}
    (hK : IsFiniteGram G K) (μ : α → ℝ) :
    0 ≤ ∑ v ∈ G, ∑ i ∈ G, μ v * μ i * K v i := by
  obtain ⟨n, ψ, hψ⟩ := hK
  have hrew : ∑ v ∈ G, ∑ i ∈ G, μ v * μ i * K v i =
      ∑ y : Fin n, (∑ v ∈ G, μ v * ψ v y) ^ 2 := by
    calc ∑ v ∈ G, ∑ i ∈ G, μ v * μ i * K v i
        = ∑ v ∈ G, ∑ i ∈ G, ∑ y : Fin n, (μ v * ψ v y) * (μ i * ψ i y) := by
          refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun i hi => ?_
          rw [hψ v hv i hi, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ v ∈ G, ∑ y : Fin n, ∑ i ∈ G, (μ v * ψ v y) * (μ i * ψ i y) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ y : Fin n, ∑ v ∈ G, ∑ i ∈ G, (μ v * ψ v y) * (μ i * ψ i y) := Finset.sum_comm
      _ = ∑ y : Fin n, (∑ v ∈ G, μ v * ψ v y) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [sq, Finset.sum_mul_sum]
  rw [hrew]
  exact Finset.sum_nonneg fun y _ => sq_nonneg _


private lemma deriv_and_snd_deriv_nonneg_of_local_min {f f' : ℝ → ℝ} {f'' δ : ℝ}
    (hδ : 0 < δ) (h0 : f 0 = 0)
    (hge : ∀ θ, |θ| < δ → 0 ≤ f θ)
    (hd : ∀ θ, |θ| < δ → HasDerivAt f (f' θ) θ)
    (hd2 : HasDerivAt f' f'' 0) : f' 0 = 0 ∧ 0 ≤ f'' := by
  have hmin : IsLocalMin f 0 := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with θ hθ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ
    rw [h0]; exact hge θ hθ
  have hf'0 : f' 0 = 0 := hmin.hasDerivAt_eq_zero (hd 0 (by simpa using hδ))
  refine ⟨hf'0, ?_⟩
  by_contra hneg
  push Not at hneg
  have htend := hd2.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (t⁻¹ * (f' t - f' 0)) < 0 := by
    have hlt := htend.eventually (gt_mem_nhds hneg)
    filter_upwards [hlt] with t ht
    simpa [smul_eq_mul] using ht
  have hmem : {t : ℝ | t⁻¹ * (f' t - f' 0) < 0} ∈ nhdsWithin 0 (Set.Ioi 0) := hev
  rw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨ε, hε, hball⟩ := hmem
  set t1 : ℝ := min (δ / 2) (ε / 2)
  have ht1pos : 0 < t1 := lt_min (by linarith) (by linarith)
  have ht1ltδ : t1 < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht1ltε : t1 < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcont : ContinuousOn f (Set.Icc 0 t1) := fun x hx =>
    (hd x (by rw [abs_of_nonneg hx.1]; exact lt_of_le_of_lt hx.2 ht1ltδ)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 t1) := fun x hx =>
    (hd x (by rw [abs_of_pos hx.1]; exact lt_trans hx.2 ht1ltδ)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope f ht1pos hcont hdiff
  have hc_ltδ : |c| < δ := by rw [abs_of_pos hc.1]; exact lt_trans hc.2 ht1ltδ
  have hc_ltε : dist c 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact lt_trans hc.2 ht1ltε
  have hf'c_neg : f' c < 0 := by
    have h1 : c⁻¹ * (f' c - f' 0) < 0 := hball ⟨hc_ltε, hc.1⟩
    rw [hf'0, sub_zero] at h1
    nlinarith [inv_pos.mpr hc.1, mul_inv_cancel₀ (ne_of_gt hc.1)]
  rw [(hd c hc_ltδ).deriv, h0, sub_zero, sub_zero] at hcmvt
  have hft1_ge : 0 ≤ f t1 := hge t1 (by rw [abs_of_pos ht1pos]; exact ht1ltδ)
  have hslope_nn : 0 ≤ f t1 / t1 := div_nonneg hft1_ge (le_of_lt ht1pos)
  linarith only [hcmvt, hf'c_neg, hslope_nn]

private lemma abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  have hpos : ∀ x : ℝ, 0 ≤ x → Real.exp x - 1 ≤ x * Real.exp x := by
    intro x hx
    let g : ℝ → ℝ := fun t => t * Real.exp t - Real.exp t + 1
    have hd : ∀ t, HasDerivAt g (t * Real.exp t) t := fun t => by
      have h1 := ((hasDerivAt_id t).mul (Real.hasDerivAt_exp t)).sub (Real.hasDerivAt_exp t)
      have h2 := h1.add (hasDerivAt_const t (1 : ℝ))
      have hfun : g = id * Real.exp - Real.exp + fun _ => (1 : ℝ) := by
        funext s; simp only [g, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
      have hder : t * Real.exp t = 1 * Real.exp t + id t * Real.exp t - Real.exp t + 0 := by
        simp only [id_eq]; ring
      rw [hfun, hder]; exact h2
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd t).deriv]; exact mul_nonneg (interior_subset ht) (le_of_lt (Real.exp_pos t)))
    have hge := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
    dsimp [g] at hge; simp only [zero_mul, Real.exp_zero] at hge
    linarith
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu))]
    exact hpos u hu
  · have hnu : 0 ≤ -u := neg_nonneg.mpr hu
    rw [abs_of_nonpos hu, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu))]
    have h1 := Real.add_one_le_exp u
    have h2 : 1 ≤ Real.exp (-u) := Real.one_le_exp hnu
    nlinarith

private lemma abs_exp_sub_one_sub_le (u : ℝ) :
    |Real.exp u - 1 - u| ≤ (1 / 2 : ℝ) * u ^ 2 * Real.exp |u| := by
  have hnonneg : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
  rw [abs_of_nonneg hnonneg]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * t ^ 2 * Real.exp t - (Real.exp t - 1 - t)
    have hd : ∀ t, HasDerivAt g ((1 / 2 : ℝ) * t ^ 2 * Real.exp t + t * Real.exp t - Real.exp t + 1) t := fun t => by
      have h1 := (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_exp t))
      have h2 := ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_id t)
      have hfun : g = (fun y => (1 / 2 : ℝ) * y ^ 2) * Real.exp - ((Real.exp - fun _ => (1 : ℝ)) - id) := by
        funext s; simp only [g, Pi.sub_apply, Pi.mul_apply, id_eq]
      have hder : (1 / 2 : ℝ) * t ^ 2 * Real.exp t + t * Real.exp t - Real.exp t + 1 =
          (1 / 2 : ℝ) * ((2 : ℕ) * t ^ (2 - 1)) * Real.exp t + (1 / 2 : ℝ) * t ^ 2 * Real.exp t - (Real.exp t - 0 - 1) := by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
      rw [hfun, hder]; exact h1.sub h2
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht0 : 0 ≤ t := interior_subset ht
          rw [(hd t).deriv]
          have h1 : Real.exp t - 1 ≤ t * Real.exp t := by
            have := abs_exp_sub_one_le t
            rwa [abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht0))] at this
          have h2 : 0 ≤ (1 / 2 : ℝ) * t ^ 2 * Real.exp t := by positivity
          linarith)
    have hge := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
    dsimp [g] at hge; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, Real.exp_zero, sub_self] at hge
    linarith
  · rw [abs_of_nonpos hu]
    have hquad : Real.exp u - 1 - u ≤ (1 / 2 : ℝ) * u ^ 2 := by
      let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * t ^ 2 - (Real.exp t - 1 - t)
      have hd : ∀ t, HasDerivAt g (t + 1 - Real.exp t) t := fun t => by
        have h1 := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
        have h2 := ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_id t)
        have hfun : g = (fun y => (1 / 2 : ℝ) * y ^ 2) - ((Real.exp - fun _ => (1 : ℝ)) - id) := by
          funext s; simp only [g, Pi.sub_apply, id_eq]
        have hder : t + 1 - Real.exp t = (1 / 2 : ℝ) * ((2 : ℕ) * t ^ (2 - 1)) - (Real.exp t - 0 - 1) := by
          simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
        rw [hfun, hder]; exact h1.sub h2
      have hanti : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
          (fun t _ => by rw [(hd t).deriv]; linarith [Real.add_one_le_exp t])
      have hge := hanti hu (le_rfl : (0 : ℝ) ∈ Set.Iic 0) hu
      dsimp [g] at hge; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.exp_zero, sub_self] at hge
      linarith
    have h1 : 1 ≤ Real.exp (-u) := Real.one_le_exp (neg_nonneg.mpr hu)
    nlinarith [sq_nonneg u]

private lemma rpow_sub_linear_le {q Γ x : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (hΓ : 2 ≤ Γ)
    (hx0 : 0 ≤ x) (hxΓ : x ≤ Γ) :
    x ^ q - x - (q - 1) * (x * Real.log x) ≤
      (max (4 * Real.exp (-2)) (Γ ^ 2 * (Real.log Γ) ^ 2) / 2) * (q - 1) ^ 2 := by
  set Λ : ℝ := max (4 * Real.exp (-2)) (Γ ^ 2 * (Real.log Γ) ^ 2)
  have hΛpos : 0 ≤ Λ := le_trans (by positivity) (le_max_left _ _)
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp [Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hq1))]
    positivity
  ·
    have hbd : ∀ s : ℝ, 1 ≤ s → s ≤ 2 → x ^ s * (Real.log x) ^ 2 ≤ Λ := by
      intro s hs1 hs2
      rcases le_total x 1 with hx1 | hx1
      ·
        have hxs : x ^ s ≤ x := by
          calc x ^ s ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hs1
            _ = x := Real.rpow_one x
        have hlogx_nonpos : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hxpos) hx1
        set u : ℝ := -Real.log x / 2
        have hu0 : 0 ≤ u := by dsimp [u]; linarith
        have hlin : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
        have hsq : u ^ 2 ≤ (Real.exp (u - 1)) ^ 2 := by nlinarith [Real.exp_pos (u - 1)]
        have hexp_sq : (Real.exp (u - 1)) ^ 2 = Real.exp (-2) / x := by
          rw [← Real.exp_nat_mul]
          have harg : (2 : ℕ) * (u - 1) = -Real.log x - 2 := by dsimp [u]; ring
          rw [harg, Real.exp_sub, Real.exp_neg, Real.exp_log hxpos, div_eq_mul_inv, ← Real.exp_neg]; ring
        have hxlog2 : x * (Real.log x) ^ 2 ≤ 4 * Real.exp (-2) := by
          have h1 : (Real.log x) ^ 2 = 4 * u ^ 2 := by dsimp [u]; ring
          rw [h1]
          have h2 : x * (4 * u ^ 2) ≤ x * (4 * (Real.exp (-2) / x)) := by nlinarith [hsq, hexp_sq]
          have h3 : x * (4 * (Real.exp (-2) / x)) = 4 * Real.exp (-2) := by field_simp [ne_of_gt hxpos]
          linarith
        exact le_trans (by nlinarith [sq_nonneg (Real.log x)]) (le_max_left _ _)
      ·
        have hxs : x ^ s ≤ Γ ^ 2 := by
          calc x ^ s ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hs2
            _ = x ^ (2 : ℕ) := Real.rpow_two x
            _ ≤ Γ ^ 2 := by nlinarith
        have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
        have hlogΓ : Real.log x ≤ Real.log Γ := Real.log_le_log hxpos hxΓ
        have hprod : x ^ s * (Real.log x) ^ 2 ≤ Γ ^ 2 * (Real.log Γ) ^ 2 :=
          mul_le_mul hxs (pow_le_pow_left₀ hlog0 hlogΓ 2) (sq_nonneg _) (by positivity)
        exact le_trans hprod (le_max_right _ _)
    let g : ℝ → ℝ := fun s => x ^ s - x - (s - 1) * (x * Real.log x) - (Λ / 2) * (s - 1) ^ 2
    let g' : ℝ → ℝ := fun s => x ^ s * Real.log x - x * Real.log x - Λ * (s - 1)
    have hpow_d : ∀ s, HasDerivAt (fun t : ℝ => x ^ t) (x ^ s * Real.log x) s := fun s => by
      have heq : (fun t : ℝ => x ^ t) = (fun t : ℝ => Real.exp (Real.log x * id t)) := by
        funext t; exact Real.rpow_def_of_pos hxpos t
      rw [heq]
      have h := ((hasDerivAt_id s).const_mul (Real.log x)).exp
      have hder : x ^ s * Real.log x = Real.exp (Real.log x * id s) * (Real.log x * 1) := by
        simp only [id_eq]; rw [← Real.rpow_def_of_pos hxpos s]; ring
      rw [hder]; exact h
    have hd1 : ∀ s, HasDerivAt g (g' s) s := fun s => by
      have h1 := hpow_d s
      have h2 := ((hasDerivAt_id s).sub (hasDerivAt_const s (1 : ℝ))).mul_const (x * Real.log x)
      have h3 := ((hasDerivAt_pow 2 (s - 1)).comp s ((hasDerivAt_id s).sub (hasDerivAt_const s (1 : ℝ)))).const_mul (Λ / 2)
      have h4 := ((h1.sub (hasDerivAt_const s x)).sub h2).sub h3
      have hfun : g = (((fun t : ℝ => x ^ t) - fun _ => x) - fun y => ((id - fun _ : ℝ => (1 : ℝ) : ℝ → ℝ) y) * (x * Real.log x)) -
          fun y => Λ / 2 * ((fun z : ℝ => z ^ 2) ∘ (id - fun _ : ℝ => (1 : ℝ) : ℝ → ℝ)) y := by
        funext t; simp only [g, Pi.sub_apply, Function.comp_apply, id_eq]
      have hder : g' s = x ^ s * Real.log x - 0 - (1 - 0) * (x * Real.log x) -
          Λ / 2 * ((2 : ℕ) * (s - 1) ^ (2 - 1) * (1 - 0)) := by
        dsimp [g']; ring
      rw [hfun, hder]; exact h4
    have hd2 : ∀ s, HasDerivAt g' (x ^ s * (Real.log x) ^ 2 - Λ) s := fun s => by
      have h1 := (hpow_d s).mul_const (Real.log x)
      have h2 := ((hasDerivAt_id s).sub (hasDerivAt_const s (1 : ℝ))).const_mul Λ
      have h3 := (h1.sub (hasDerivAt_const s (x * Real.log x))).sub h2
      have hfun : g' = ((fun t : ℝ => x ^ t * Real.log x) - fun _ => x * Real.log x) -
          fun y => Λ * ((id - fun _ : ℝ => (1 : ℝ) : ℝ → ℝ) y) := by
        funext t; simp only [g', Pi.sub_apply, id_eq]
      have hder : x ^ s * (Real.log x) ^ 2 - Λ = x ^ s * Real.log x * Real.log x - 0 - Λ * (1 - 0) := by ring
      rw [hfun, hder]; exact h3
    have hanti' : AntitoneOn g' (Set.Icc 1 2) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 1 2)
        (fun s _ => (hd2 s).continuousAt.continuousWithinAt)
        (fun s _ => (hd2 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          rw [(hd2 s).deriv]
          linarith [hbd s hs'.1 hs'.2])
    have hg'1 : g' 1 = 0 := by dsimp [g']; rw [Real.rpow_one]; ring
    have hanti : AntitoneOn g (Set.Icc 1 2) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 1 2)
        (fun s _ => (hd1 s).continuousAt.continuousWithinAt)
        (fun s _ => (hd1 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          rw [(hd1 s).deriv, ← hg'1]
          exact hanti' (Set.left_mem_Icc.mpr (by norm_num)) hs' hs'.1)
    have hg1 : g 1 = 0 := by dsimp [g]; rw [Real.rpow_one]; ring
    have hle := hanti (Set.left_mem_Icc.mpr (by norm_num)) ⟨le_of_lt hq1, hq2⟩ (le_of_lt hq1)
    rw [hg1] at hle; dsimp [g] at hle; linarith

private lemma log_one_add_quad_err {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  have hab := abs_le.mp hu
  have h1u : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) - u ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1u]
  rw [abs_of_nonpos hup]
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - t + t ^ 2
  have hd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt g (t * (1 + 2 * t) / (1 + t)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h1 := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log (ne_of_gt h1t)
    have h2 := (h1.sub (hasDerivAt_id t)).add (hasDerivAt_pow 2 t)
    have hfun : g = ((fun y => Real.log (((fun _ : ℝ => (1 : ℝ)) + id : ℝ → ℝ) y)) - id) + fun y => y ^ 2 := by
      funext s; simp only [g, Pi.add_apply, Pi.sub_apply, id_eq]
    have hder : t * (1 + 2 * t) / (1 + t) = (0 + 1) / (1 + t) - 1 + (2 : ℕ) * t ^ (2 - 1) := by
      have h21 : (2 : ℕ) - 1 = 1 := rfl; rw [h21, pow_one]; push_cast; field_simp [ne_of_gt h1t]; ring
    rw [hfun, hder]; exact h2
  rcases le_total 0 u with hu0 | hu0
  · have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun t ht => (hd t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hd t ⟨by linarith [(interior_subset ht).1], (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hd t ⟨by linarith [ht'.1], ht'.2⟩).deriv]
          have h1t : 0 < 1 + t := by linarith [ht'.1]
          exact div_nonneg (by nlinarith [ht'.1]) (le_of_lt h1t))
    have hge := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hu0, hab.2⟩ hu0
    dsimp [g] at hge; simp at hge; linarith
  · have hanti : AntitoneOn g (Set.Icc (-1 / 2) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0)
        (fun t ht => (hd t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hd t ⟨(interior_subset ht).1, by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hd t ⟨ht'.1, by linarith [ht'.2]⟩).deriv]
          have h1t : 0 < 1 + t := by linarith [ht'.1]
          have hnum : t * (1 + 2 * t) ≤ 0 := by nlinarith [ht'.1, ht'.2]
          exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt h1t))
    have hge := hanti ⟨by linarith only [hab.1], hu0⟩ (Set.right_mem_Icc.mpr (by norm_num : (-1 / 2 : ℝ) ≤ 0)) hu0
    dsimp [g] at hge; simp at hge; linarith

private lemma exp_moment_of_supp_card {α : Type*} [DecidableEq α]
    {S : Finset α} {lam : α → ℝ} {r : ℝ}
    (hS : S.Nonempty) (hlam_pos : ∀ y ∈ S, 0 < lam y) (hlam_sum : ∑ y ∈ S, lam y = 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hsupp : ∀ T : Finset α, T ⊆ S → T.Nonempty → ∑ y ∈ T, lam y ≤ ((T.card : ℝ) / (S.card : ℝ)) ^ r) :
    let c0 : ℝ := r / 2
    ∑ y ∈ S, lam y * Real.exp (c0 * |Real.log ((S.card : ℝ) * lam y)|) ≤
      Real.exp c0 * (1 / (1 - Real.exp (c0 - r)) + 1 / (1 - Real.exp (c0 - 1))) := by
  intro c0
  have hspos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  let Z : α → ℝ := fun y => Real.log ((S.card : ℝ) * lam y)
  let K : ℕ := S.sup (fun y => Nat.floor |Z y|) + 1
  have hgeom : ∀ (q : ℝ), 0 ≤ q → q < 1 → ∀ m : ℕ, ∑ k ∈ Finset.range m, q ^ k ≤ 1 / (1 - q) := by
    intro q hq0 hq1 m
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hmul : (1 - q) * ∑ k ∈ Finset.range m, q ^ k = 1 - q ^ m := by
      have := geom_sum_mul q m
      linarith
    have hqm : 0 ≤ q ^ m := pow_nonneg hq0 m
    rw [le_div_iff₀ h1q]; nlinarith
  have hterm : ∀ y ∈ S, lam y * Real.exp (c0 * |Z y|) ≤
      ∑ k ∈ Finset.range K,
        (if k = Nat.floor |Z y| ∧ 0 ≤ Z y then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0) +
      ∑ k ∈ Finset.range K,
        (if k = Nat.floor |Z y| ∧ Z y < 0 then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0) := by
    intro y hy
    have hky : Nat.floor |Z y| ∈ Finset.range K := by
      rw [Finset.mem_range]; dsimp [K]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun z => Nat.floor |Z z|) hy)
    have habs_lt : |Z y| < (Nat.floor |Z y| : ℝ) + 1 := Nat.lt_floor_add_one |Z y|
    have hexp_le : Real.exp (c0 * |Z y|) ≤ Real.exp (c0 * ((Nat.floor |Z y| : ℝ) + 1)) :=
      Real.exp_le_exp.mpr (by dsimp [c0]; nlinarith [habs_lt, hr0])
    rcases le_or_gt 0 (Z y) with hZ | hZ
    · have h1 : ∑ k ∈ Finset.range K,
          (if k = Nat.floor |Z y| ∧ 0 ≤ Z y then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0) =
          lam y * Real.exp (c0 * ((Nat.floor |Z y| : ℝ) + 1)) := by
        rw [Finset.sum_eq_single (Nat.floor |Z y|)]
        · simp [hZ]
        · intro k _ hne; simp [hne]
        · intro hnot; exact absurd hky hnot
      have h2 : ∑ k ∈ Finset.range K,
          (if k = Nat.floor |Z y| ∧ Z y < 0 then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [not_lt.mpr hZ]
      rw [h1, h2, add_zero]
      exact mul_le_mul_of_nonneg_left hexp_le (le_of_lt (hlam_pos y hy))
    · have h1 : ∑ k ∈ Finset.range K,
          (if k = Nat.floor |Z y| ∧ 0 ≤ Z y then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [not_le.mpr hZ]
      have h2 : ∑ k ∈ Finset.range K,
          (if k = Nat.floor |Z y| ∧ Z y < 0 then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0) =
          lam y * Real.exp (c0 * ((Nat.floor |Z y| : ℝ) + 1)) := by
        rw [Finset.sum_eq_single (Nat.floor |Z y|)]
        · simp [hZ]
        · intro k _ hne; simp [hne]
        · intro hnot; exact absurd hky hnot
      rw [h1, h2, zero_add]
      exact mul_le_mul_of_nonneg_left hexp_le (le_of_lt (hlam_pos y hy))
  have hsum_le : ∑ y ∈ S, lam y * Real.exp (c0 * |Z y|) ≤
      (∑ k ∈ Finset.range K, Real.exp (c0 * ((k : ℝ) + 1)) * Real.exp (-r * (k : ℝ))) +
      (∑ k ∈ Finset.range K, Real.exp (c0 * ((k : ℝ) + 1)) * Real.exp (-(k : ℝ))) := by
    calc ∑ y ∈ S, lam y * Real.exp (c0 * |Z y|)
        ≤ ∑ y ∈ S, ((∑ k ∈ Finset.range K,
            (if k = Nat.floor |Z y| ∧ 0 ≤ Z y then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0)) +
          (∑ k ∈ Finset.range K,
            (if k = Nat.floor |Z y| ∧ Z y < 0 then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0))) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range K, ∑ y ∈ S,
            if k = Nat.floor |Z y| ∧ 0 ≤ Z y then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0) +
          (∑ k ∈ Finset.range K, ∑ y ∈ S,
            if k = Nat.floor |Z y| ∧ Z y < 0 then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0) := by
          rw [Finset.sum_add_distrib]; congr 1 <;> exact Finset.sum_comm
      _ ≤ (∑ k ∈ Finset.range K, Real.exp (c0 * ((k : ℝ) + 1)) * Real.exp (-r * (k : ℝ))) +
          (∑ k ∈ Finset.range K, Real.exp (c0 * ((k : ℝ) + 1)) * Real.exp (-(k : ℝ))) := by
          refine add_le_add (Finset.sum_le_sum fun k _ => ?_) (Finset.sum_le_sum fun k _ => ?_)
          ·
            set Tk : Finset α := S.filter fun y => (k : ℝ) ≤ Z y
            have hinner : ∑ y ∈ S, (if k = Nat.floor |Z y| ∧ 0 ≤ Z y then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0) ≤
                (∑ y ∈ Tk, lam y) * Real.exp (c0 * ((k : ℝ) + 1)) := by
              rw [Finset.sum_mul, ← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ => mul_nonneg (le_of_lt (hlam_pos y (Finset.filter_subset _ _ hy))) (le_of_lt (Real.exp_pos _))
              intro y hy
              simp only [Finset.mem_filter, Tk] at hy ⊢
              refine ⟨hy.1, ?_⟩
              have hfl : (Nat.floor |Z y| : ℝ) ≤ |Z y| := Nat.floor_le (abs_nonneg _)
              rw [← hy.2.1, abs_of_nonneg hy.2.2] at hfl; exact hfl
            have hTk_bd : ∑ y ∈ Tk, lam y ≤ Real.exp (-r * (k : ℝ)) := by
              by_cases hne : Tk.Nonempty
              · have hcard_bd : (Tk.card : ℝ) / (S.card : ℝ) ≤ Real.exp (-(k : ℝ)) := by
                  have hlow : (Tk.card : ℝ) * (Real.exp (k : ℝ) / S.card) ≤ ∑ y ∈ Tk, lam y := by
                    calc (Tk.card : ℝ) * (Real.exp (k : ℝ) / S.card)
                        = ∑ _y ∈ Tk, (Real.exp (k : ℝ) / S.card) := by simp
                      _ ≤ ∑ y ∈ Tk, lam y := Finset.sum_le_sum fun y hy => by
                          have hy' := (Finset.mem_filter.mp hy)
                          have h1 : Real.exp (k : ℝ) ≤ Real.exp (Z y) := Real.exp_le_exp.mpr hy'.2
                          rw [Real.exp_log (mul_pos hspos (hlam_pos y hy'.1))] at h1
                          exact (div_le_iff₀ hspos).mpr (by linarith)
                  have hsum1 : ∑ y ∈ Tk, lam y ≤ 1 := by
                    rw [← hlam_sum]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y hy _ => le_of_lt (hlam_pos y hy)
                  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
                  have hmul1 : (Tk.card : ℝ) / (S.card : ℝ) * Real.exp (k : ℝ) = (Tk.card : ℝ) * (Real.exp (k : ℝ) / S.card) := by ring
                  linarith
                calc ∑ y ∈ Tk, lam y ≤ ((Tk.card : ℝ) / (S.card : ℝ)) ^ r := hsupp Tk (Finset.filter_subset _ _) hne
                  _ ≤ (Real.exp (-(k : ℝ))) ^ r := Real.rpow_le_rpow (by positivity) hcard_bd (le_of_lt hr0)
                  _ = Real.exp (-r * (k : ℝ)) := by rw [← Real.exp_mul]; congr 1; ring
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
                exact le_of_lt (Real.exp_pos _)
            nlinarith [Real.exp_pos (c0 * ((k : ℝ) + 1))]
          ·
            set Uk : Finset α := S.filter fun y => Z y ≤ -(k : ℝ)
            have hinner : ∑ y ∈ S, (if k = Nat.floor |Z y| ∧ Z y < 0 then lam y * Real.exp (c0 * ((k : ℝ) + 1)) else 0) ≤
                (∑ y ∈ Uk, lam y) * Real.exp (c0 * ((k : ℝ) + 1)) := by
              rw [Finset.sum_mul, ← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ => mul_nonneg (le_of_lt (hlam_pos y (Finset.filter_subset _ _ hy))) (le_of_lt (Real.exp_pos _))
              intro y hy
              simp only [Finset.mem_filter, Uk] at hy ⊢
              refine ⟨hy.1, ?_⟩
              have hfl : (Nat.floor |Z y| : ℝ) ≤ |Z y| := Nat.floor_le (abs_nonneg _)
              rw [← hy.2.1, abs_of_neg hy.2.2] at hfl; linarith
            have hUk_bd : ∑ y ∈ Uk, lam y ≤ Real.exp (-(k : ℝ)) := by
              calc ∑ y ∈ Uk, lam y
                  ≤ ∑ _y ∈ Uk, (Real.exp (-(k : ℝ)) / S.card) := Finset.sum_le_sum fun y hy => by
                      have hy' := Finset.mem_filter.mp hy
                      have h1 : Real.exp (Z y) ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr hy'.2
                      rw [Real.exp_log (mul_pos hspos (hlam_pos y hy'.1))] at h1
                      exact (le_div_iff₀ hspos).mpr (by linarith)
                _ = (Uk.card : ℝ) * (Real.exp (-(k : ℝ)) / S.card) := by simp
                _ ≤ (S.card : ℝ) * (Real.exp (-(k : ℝ)) / S.card) := by
                      have hc : (Uk.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
                      exact mul_le_mul_of_nonneg_right hc (by positivity)
                _ = Real.exp (-(k : ℝ)) := by field_simp [ne_of_gt hspos]
            nlinarith [Real.exp_pos (c0 * ((k : ℝ) + 1))]
  have hs1 : ∑ k ∈ Finset.range K, Real.exp (c0 * ((k : ℝ) + 1)) * Real.exp (-r * (k : ℝ)) =
      Real.exp c0 * ∑ k ∈ Finset.range K, (Real.exp (c0 - r)) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hs2 : ∑ k ∈ Finset.range K, Real.exp (c0 * ((k : ℝ) + 1)) * Real.exp (-(k : ℝ)) =
      Real.exp c0 * ∑ k ∈ Finset.range K, (Real.exp (c0 - 1)) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hs1, hs2] at hsum_le
  have hq1 : Real.exp (c0 - r) < 1 := Real.exp_lt_one_iff.mpr (by dsimp [c0]; linarith)
  have hq2 : Real.exp (c0 - 1) < 1 := Real.exp_lt_one_iff.mpr (by dsimp [c0]; linarith)
  have hb1 := hgeom (Real.exp (c0 - r)) (le_of_lt (Real.exp_pos _)) hq1 K
  have hb2 := hgeom (Real.exp (c0 - 1)) (le_of_lt (Real.exp_pos _)) hq2 K
  nlinarith [Real.exp_pos c0]


section MultiWalkCore

open scoped Classical

variable {N : ℕ} (c : Fin N → Fin N → Fin 3) (I : Finset (Fin 3))
variable (p L u : Fin 3 → ℝ) (η : ℝ) (n : ℕ)

private noncomputable def adjInd (j : Fin 3) (i y : Fin N) : ℝ :=
  if y ≠ i ∧ c i y = j then 1 else 0

private noncomputable def colMean (j : Fin 3) (S : Finset (Fin N)) (ν : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ y ∈ S, ν y * adjInd c j i y

private noncomputable def multiV (X : Finset (Fin N)) (S : Fin 3 → Finset (Fin N))
    (ν : Fin 3 → Fin N → ℝ) (β : Fin 3 → ℝ) : ℝ :=
  ∑ i ∈ X, ∏ j ∈ I, (β j * max 0 (colMean c j (S j) (ν j) i - p j - β j)) ^ n

private noncomputable def multiObj (X : Finset (Fin N)) (h : Fin 3 → ℕ)
    (S : Fin 3 → Finset (Fin N)) (ν : Fin 3 → Fin N → ℝ) (β : Fin 3 → ℝ) : ℝ :=
  Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) * multiV c I p n X S ν β *
    ∏ j ∈ I, (∑ y ∈ S j, (ν j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
      ((S j).card : ℝ) ^ (-η)

private def multiDom (S : Fin 3 → Finset (Fin N)) :
    Set ((Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ)) :=
  { x | (∀ j : Fin 3, ∀ y : Fin N, 0 ≤ x.1 j y ∧ x.1 j y ≤ 1) ∧
        (∀ j ∈ I, (∑ y ∈ S j, x.1 j y = 1) ∧ (∀ y, y ∉ S j → x.1 j y = 0)) ∧
        (∀ j : Fin 3, j ∉ I → ∀ y, x.1 j y = 0) ∧
        (∀ j : Fin 3, 0 ≤ x.2 j ∧ x.2 j ≤ 1) }

private lemma multiDom_isCompact (S : Fin 3 → Finset (Fin N)) : IsCompact (multiDom I S) := by
  let box : Set ((Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ)) :=
    (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : multiDom I S ⊆ box := fun x hx =>
    ⟨fun j _ y _ => hx.1 j y, fun j _ => hx.2.2.2 j⟩
  have hclosed : IsClosed (multiDom I S) := by
    have h1 : IsClosed { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) | ∀ j y, 0 ≤ x.1 j y ∧ x.1 j y ≤ 1 } := by
      have heq : { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) | ∀ j y, 0 ≤ x.1 j y ∧ x.1 j y ≤ 1 } =
          ⋂ j : Fin 3, ⋂ y : Fin N, { x | 0 ≤ x.1 j y ∧ x.1 j y ≤ 1 } := by ext x; simp
      rw [heq]; exact isClosed_iInter fun j => isClosed_iInter fun y =>
        (isClosed_le continuous_const (by fun_prop : Continuous fun x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) => x.1 j y)).inter
        (isClosed_le (by fun_prop : Continuous fun x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) => x.1 j y) continuous_const)
    have h2 : IsClosed { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) |
        ∀ j ∈ I, (∑ y ∈ S j, x.1 j y = 1) ∧ (∀ y, y ∉ S j → x.1 j y = 0) } := by
      have heq : { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) |
          ∀ j ∈ I, (∑ y ∈ S j, x.1 j y = 1) ∧ (∀ y, y ∉ S j → x.1 j y = 0) } =
          ⋂ j ∈ I, ({ x | ∑ y ∈ S j, x.1 j y = 1 } ∩ ⋂ y : Fin N, ⋂ (_ : y ∉ S j), { x | x.1 j y = 0 }) := by
        ext x; simp
      rw [heq]; exact isClosed_biInter fun j _ =>
        (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun y => isClosed_iInter fun _ =>
          isClosed_eq ((continuous_apply y).comp ((continuous_apply j).comp continuous_fst)) continuous_const)
    have h3 : IsClosed { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) | ∀ j, j ∉ I → ∀ y, x.1 j y = 0 } := by
      have heq : { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) | ∀ j, j ∉ I → ∀ y, x.1 j y = 0 } =
          ⋂ j : Fin 3, ⋂ (_ : j ∉ I), ⋂ y : Fin N, { x | x.1 j y = 0 } := by ext x; simp
      rw [heq]; exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun y =>
        isClosed_eq ((continuous_apply y).comp ((continuous_apply j).comp continuous_fst)) continuous_const
    have h4 : IsClosed { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) | ∀ j, 0 ≤ x.2 j ∧ x.2 j ≤ 1 } := by
      have heq : { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) | ∀ j, 0 ≤ x.2 j ∧ x.2 j ≤ 1 } =
          ⋂ j : Fin 3, { x | 0 ≤ x.2 j ∧ x.2 j ≤ 1 } := by ext x; simp
      rw [heq]; exact isClosed_iInter fun j =>
        (isClosed_le continuous_const ((continuous_apply j).comp continuous_snd)).inter
        (isClosed_le ((continuous_apply j).comp continuous_snd) continuous_const)
    have hdom_eq : multiDom I S =
        { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) | ∀ j y, 0 ≤ x.1 j y ∧ x.1 j y ≤ 1 } ∩
        { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) | ∀ j ∈ I, (∑ y ∈ S j, x.1 j y = 1) ∧ (∀ y, y ∉ S j → x.1 j y = 0) } ∩
        { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) | ∀ j, j ∉ I → ∀ y, x.1 j y = 0 } ∩
        { x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) | ∀ j, 0 ≤ x.2 j ∧ x.2 j ≤ 1 } := by
      ext x; simp [multiDom, and_assoc]
    rw [hdom_eq]
    exact ((h1.inter h2).inter h3).inter h4
  exact hbox.of_isClosed_subset hclosed hsub

private lemma multiDom_nonempty {S : Fin 3 → Finset (Fin N)} (hS : ∀ j ∈ I, (S j).Nonempty) :
    (multiDom I S).Nonempty := by
  refine ⟨(fun j y => if j ∈ I ∧ y ∈ S j then 1 / ((S j).card : ℝ) else 0, fun _ => 0), ?_, ?_, ?_, ?_⟩
  · intro j y; dsimp only; split_ifs with h
    · have hc : (1 : ℝ) ≤ (S j).card := by exact_mod_cast (hS j h.1).card_pos
      exact ⟨by positivity, (div_le_one (by linarith)).mpr hc⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro j hj
    have hcpos : (0 : ℝ) < (S j).card := by exact_mod_cast (hS j hj).card_pos
    refine ⟨?_, fun y hy => by simp [hy]⟩
    have : ∑ y ∈ S j, (if j ∈ I ∧ y ∈ S j then 1 / ((S j).card : ℝ) else 0) =
        ∑ _y ∈ S j, (1 / ((S j).card : ℝ)) :=
      Finset.sum_congr rfl fun y hy => by simp [hj, hy]
    rw [this, Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hcpos]
  · intro j hj y; simp [hj]
  · intro _; exact ⟨le_refl 0, zero_le_one⟩

private lemma lq_sum_pos {S : Finset (Fin N)} {ν : Fin N → ℝ} {q : ℝ}
    (_hS : S.Nonempty) (hν0 : ∀ y ∈ S, 0 ≤ ν y) (hνsum : ∑ y ∈ S, ν y = 1) (_hq : 0 < q) :
    0 < ∑ y ∈ S, (ν y) ^ q := by
  have hex : ∃ y ∈ S, 0 < ν y := by
    by_contra hall; push Not at hall
    have : ∑ y ∈ S, ν y ≤ 0 := Finset.sum_nonpos fun y hy => hall y hy
    linarith
  obtain ⟨y0, hy0, hpos0⟩ := hex
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hpos0 q)
    (Finset.single_le_sum (fun y hy => Real.rpow_nonneg (hν0 y hy) q) hy0)

private lemma lq_inv_pow_le_card {S : Finset (Fin N)} {ν : Fin N → ℝ} {L : ℝ} {n : ℕ}
    (hS : S.Nonempty) (hν0 : ∀ y ∈ S, 0 ≤ ν y) (hνsum : ∑ y ∈ S, ν y = 1)
    (hL0 : 0 < L) (hnL : L < (n : ℝ)) :
    (∑ y ∈ S, (ν y) ^ ((n : ℝ) / ((n : ℝ) - L))) ^ (-((n : ℝ) - L)) ≤ ((S.card : ℝ)) ^ L := by
  set q : ℝ := (n : ℝ) / ((n : ℝ) - L)
  have hnL_pos : 0 < (n : ℝ) - L := sub_pos.mpr hnL
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div hnL_pos]; linarith
  have hspos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ q) := convexOn_rpow (le_of_lt hq1)
  have hjensen := hconv.map_sum_le (t := S) (w := fun _ => 1 / (S.card : ℝ)) (p := ν)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hspos])
    (fun y hy => hν0 y hy)
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.mul_sum, hνsum, mul_one, ← Finset.mul_sum] at hjensen
  have hsum_ge : ((S.card : ℝ)) ^ (1 - q) ≤ ∑ y ∈ S, (ν y) ^ q := by
    have h1 : (1 / (S.card : ℝ)) ^ q = ((S.card : ℝ)) ^ (-q) := by
      rw [one_div, Real.inv_rpow (le_of_lt hspos), Real.rpow_neg (le_of_lt hspos)]
    rw [h1] at hjensen
    have h2 : ((S.card : ℝ)) * ((S.card : ℝ)) ^ (-q) = ((S.card : ℝ)) ^ (1 - q) := by
      have hexp : (1 : ℝ) + -q = 1 - q := by ring
      rw [← hexp, ← Real.rpow_one_add' (le_of_lt hspos) (by linarith)]
    have h3 := mul_le_mul_of_nonneg_left hjensen (le_of_lt hspos)
    rw [h2, ← mul_assoc, mul_one_div_cancel (ne_of_gt hspos), one_mul] at h3
    exact h3
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hspos (1 - q)) hsum_ge
    (by linarith : -((n : ℝ) - L) ≤ 0)
  rw [← Real.rpow_mul (le_of_lt hspos)] at hpow
  have hexp : (1 - q) * (-((n : ℝ) - L)) = L := by
    dsimp [q]; field_simp [ne_of_gt hnL_pos]; ring
  rwa [hexp] at hpow

private lemma multiObj_continuousOn (X : Finset (Fin N)) (h : Fin 3 → ℕ)
    (S : Fin 3 → Finset (Fin N)) (hS : ∀ j ∈ I, (S j).Nonempty)
    (hL : ∀ j ∈ I, 0 < L j ∧ L j < (n : ℝ)) :
    ContinuousOn (fun x : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) => multiObj c I p L u η n X h S x.1 x.2)
      (multiDom I S) := by
  intro x hx
  unfold multiObj multiV colMean
  have h1 : ContinuousAt (fun z : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) =>
      Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) *
      ∑ i ∈ X, ∏ j ∈ I, (z.2 j * max 0 ((∑ y ∈ S j, z.1 j y * adjInd c j i y) - p j - z.2 j)) ^ n) x := by
    fun_prop
  have h2 : ContinuousAt (fun z : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) =>
      ∏ j ∈ I, (∑ y ∈ S j, (z.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
        ((S j).card : ℝ) ^ (-η)) x := by
    have hfac : ∀ j ∈ I, ContinuousAt (fun z : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) =>
        (∑ y ∈ S j, (z.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
          ((S j).card : ℝ) ^ (-η)) x := fun j hj => by
      have hnLj : 0 < (n : ℝ) - L j := sub_pos.mpr (hL j hj).2
      have hqj : 0 < (n : ℝ) / ((n : ℝ) - L j) := div_pos (lt_trans (hL j hj).1 (hL j hj).2) hnLj
      have hsum_cont : ContinuousAt (fun z : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) =>
          ∑ y ∈ S j, (z.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) x := by
        have hqj_nn : 0 ≤ (n : ℝ) / ((n : ℝ) - L j) := le_of_lt hqj
        fun_prop
      have hsum_pos : 0 < ∑ y ∈ S j, (x.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j)) :=
        lq_sum_pos (hS j hj) (fun y _ => (hx.1 j y).1) (hx.2.1 j hj).1 hqj
      have hrpow_cont : ContinuousAt (fun z : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) =>
          (∑ y ∈ S j, (z.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j))) x :=
        (Real.continuousAt_rpow_const (∑ y ∈ S j, (x.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) (-((n : ℝ) - L j))
          (Or.inl (ne_of_gt hsum_pos))).comp (f := fun z : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) =>
            ∑ y ∈ S j, (z.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) hsum_cont
      exact hrpow_cont.mul continuousAt_const
    have hprod_cont : ∀ (J : Finset (Fin 3)), (∀ j ∈ J, ContinuousAt (fun z : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) =>
        (∑ y ∈ S j, (z.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
          ((S j).card : ℝ) ^ (-η)) x) →
        ContinuousAt (fun z : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) =>
          ∏ j ∈ J, (∑ y ∈ S j, (z.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
            ((S j).card : ℝ) ^ (-η)) x := by
      intro J
      induction J using Finset.induction with
      | empty => intro _; simpa using continuousAt_const
      | @insert a s ha ih =>
        intro hmem
        have heq : (fun z : (Fin 3 → Fin N → ℝ) × (Fin 3 → ℝ) =>
            ∏ j ∈ insert a s, (∑ y ∈ S j, (z.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
              ((S j).card : ℝ) ^ (-η)) =
            (fun z => ((∑ y ∈ S a, (z.1 a y) ^ ((n : ℝ) / ((n : ℝ) - L a))) ^ (-((n : ℝ) - L a)) *
              ((S a).card : ℝ) ^ (-η)) *
              ∏ j ∈ s, (∑ y ∈ S j, (z.1 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
                ((S j).card : ℝ) ^ (-η)) := by
          funext z; exact Finset.prod_insert ha
        rw [heq]
        exact (hmem a (Finset.mem_insert_self a s)).mul (ih fun j hj => hmem j (Finset.mem_insert_of_mem hj))
    exact hprod_cont I hfac
  exact (h1.mul h2).continuousWithinAt

private lemma exists_global_max
    (hI : I.Nonempty) (hp0 : ∀ j ∈ I, 0 < p j) (_hp1 : ∀ j ∈ I, p j < 1)
    (hη : 0 < η) (hL : ∀ j ∈ I, 0 < L j ∧ L j < (n : ℝ)) (hn0 : 0 < n)
    {f d : ℝ} (hf0 : 0 < f) (hd0 : 0 < d)
    {W X0 : Finset (Fin N)} (hW : W.Nonempty) (hX0W : X0 ⊆ W)
    (hX0f : f * (W.card : ℝ) ≤ (X0.card : ℝ))
    (hdeg : ∀ v ∈ X0, ∀ j ∈ I, (p j + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W j v).card : ℝ)) :
    ∃ (X : Finset (Fin N)) (Y : Fin 3 → Finset (Fin N)) (h : Fin 3 → ℕ)
      (S : Fin 3 → Finset (Fin N)) (ν : Fin 3 → Fin N → ℝ) (β : Fin 3 → ℝ),
      MultiWalk c I X0 (fun _ => W) h X Y ∧
      (∀ j ∈ I, S j ⊆ Y j ∧ (S j).Nonempty) ∧
      (ν, β) ∈ multiDom I S ∧
      0 < multiV c I p n X S ν β ∧
      (∀ j ∈ I, 0 < β j ∧ β j < 1 - p j) ∧
      (∀ j ∈ I, ∀ y ∈ S j, 0 < ν j y) ∧
      f * d ^ (2 * n * I.card) * (W.card : ℝ) ^ (1 + ∑ j ∈ I, (L j - η)) ≤ multiObj c I p L u η n X h S ν β ∧
      (∀ (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)) (h' : Fin 3 → ℕ)
         (S' : Fin 3 → Finset (Fin N)) (ν' : Fin 3 → Fin N → ℝ) (β' : Fin 3 → ℝ),
         MultiWalk c I X0 (fun _ => W) h' X' Y' →
         (∀ j ∈ I, S' j ⊆ Y' j ∧ (S' j).Nonempty) →
         (ν', β') ∈ multiDom I S' →
         multiObj c I p L u η n X' h' S' ν' β' ≤ multiObj c I p L u η n X h S ν β) := by
  have hX0ne : X0.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hem
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
    rw [hem, Finset.card_empty, Nat.cast_zero] at hX0f
    nlinarith
  have hd_lt : ∀ j ∈ I, d < (1 - p j) / 2 := by
    intro j hj
    obtain ⟨v, hv⟩ := hX0ne
    have hlt : (colorNbhd c W j v).card < W.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : v ∈ colorNbhd c W j v := by rw [heq]; exact hX0W hv
      simp [colorNbhd] at hmem
    have hltR : ((colorNbhd c W j v).card : ℝ) < W.card := by exact_mod_cast hlt
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
    have h1 := hdeg v hv j hj
    nlinarith
  have hd_lt1 : d < 1 := by
    obtain ⟨j, hj⟩ := hI
    linarith [hd_lt j hj, hp0 j hj]
  let St := Finset (Fin N) × (Fin 3 → Finset (Fin N)) × (Fin 3 → Fin (X0.card + 1)) × (Fin 3 → Finset (Fin N))
  let validSt : St → Prop := fun st =>
    MultiWalk c I X0 (fun _ => W) (fun a => (st.2.2.1 a).1) st.1 st.2.1 ∧
    (∀ j ∈ I, st.2.2.2 j ⊆ st.2.1 j ∧ (st.2.2.2 j).Nonempty)
  let stFin : Finset St := Finset.univ.filter validSt
  let st0 : St := (X0, fun _ => W, fun _ => ⟨0, Nat.succ_pos _⟩, fun _ => W)
  have hst0_mem : st0 ∈ stFin := by
    simp only [stFin, Finset.mem_filter, Finset.mem_univ, true_and, validSt, st0]
    exact ⟨MultiWalk.nil hX0ne, fun _ _ => ⟨Finset.Subset.refl W, hW⟩⟩
  have hmax_each : ∀ st ∈ stFin, ∃ x ∈ multiDom I st.2.2.2,
      IsMaxOn (fun z => multiObj c I p L u η n st.1 (fun a => (st.2.2.1 a).1) st.2.2.2 z.1 z.2)
        (multiDom I st.2.2.2) x := fun st hst => by
    have hvalid := (Finset.mem_filter.mp hst).2
    exact (multiDom_isCompact I st.2.2.2).exists_isMaxOn
      (multiDom_nonempty I fun j hj => (hvalid.2 j hj).2)
      (multiObj_continuousOn c I p L u η n st.1 (fun a => (st.2.2.1 a).1) st.2.2.2
        (fun j hj => (hvalid.2 j hj).2) hL)
  let bestVal : St → ℝ := fun st =>
    if hst : st ∈ stFin then
      let x := Classical.choose (hmax_each st hst)
      multiObj c I p L u η n st.1 (fun a => (st.2.2.1 a).1) st.2.2.2 x.1 x.2
    else 0
  obtain ⟨stB, hstB_mem, hstB_max⟩ := stFin.exists_max_image bestVal ⟨st0, hst0_mem⟩
  let xB := Classical.choose (hmax_each stB hstB_mem)
  have hxB_spec := Classical.choose_spec (hmax_each stB hstB_mem)
  have hvalidB := (Finset.mem_filter.mp hstB_mem).2
  set X := stB.1
  set Y := stB.2.1
  set h : Fin 3 → ℕ := fun a => (stB.2.2.1 a).1
  set S := stB.2.2.2
  set ν := xB.1
  set β := xB.2
  have hglob : ∀ (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)) (h' : Fin 3 → ℕ)
      (S' : Fin 3 → Finset (Fin N)) (ν' : Fin 3 → Fin N → ℝ) (β' : Fin 3 → ℝ),
      MultiWalk c I X0 (fun _ => W) h' X' Y' →
      (∀ j ∈ I, S' j ⊆ Y' j ∧ (S' j).Nonempty) →
      (ν', β') ∈ multiDom I S' →
      multiObj c I p L u η n X' h' S' ν' β' ≤ multiObj c I p L u η n X h S ν β := by
    intro X' Y' h' S' ν' β' hw' hS' hdom'
    have hinv' := hw'.invariants (fun _ _ => hX0W)
    have hh'_lt : ∀ a : Fin 3, h' a < X0.card + 1 := fun a => by
      have h1 : h' a ≤ ∑ b : Fin 3, h' b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
    let st' : St := (X', Y', fun a => ⟨h' a, hh'_lt a⟩, S')
    have hst'_mem : st' ∈ stFin := by
      simp only [stFin, Finset.mem_filter, Finset.mem_univ, true_and, validSt, st']
      exact ⟨hw', hS'⟩
    have hle1 : multiObj c I p L u η n X' h' S' ν' β' ≤ bestVal st' := by
      dsimp [bestVal]; rw [dite_eq_left hst'_mem]
      exact (Classical.choose_spec (hmax_each st' hst'_mem)).2 hdom'
    have hle2 : bestVal st' ≤ bestVal stB := hstB_max st' hst'_mem
    have hB_eq : bestVal stB = multiObj c I p L u η n X h S ν β := by
      dsimp [bestVal]; rw [dite_eq_left hstB_mem]
    linarith
  let ν0 : Fin 3 → Fin N → ℝ := fun j y => if j ∈ I ∧ y ∈ W then 1 / (W.card : ℝ) else 0
  let β0 : Fin 3 → ℝ := fun _ => d
  have hdom0 : (ν0, β0) ∈ multiDom I (fun _ => W) := by
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
    have hW1 : (1 : ℝ) ≤ W.card := by exact_mod_cast hW.card_pos
    refine ⟨fun j y => ?_, fun j hj => ?_, fun j hj y => by simp [ν0, hj], fun _ => ⟨le_of_lt hd0, le_of_lt hd_lt1⟩⟩
    · dsimp [ν0]; split_ifs
      · exact ⟨by positivity, (div_le_one hWpos).mpr hW1⟩
      · exact ⟨le_refl 0, zero_le_one⟩
    · refine ⟨?_, fun y hy => by simp [ν0, hy]⟩
      have : ∑ y ∈ W, ν0 j y = ∑ _y ∈ W, (1 / (W.card : ℝ)) :=
        Finset.sum_congr rfl fun y hy => by simp [ν0, hj, hy]
      rw [this, Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hWpos]
  have hinit_le : f * d ^ (2 * n * I.card) * (W.card : ℝ) ^ (1 + ∑ j ∈ I, (L j - η)) ≤
      multiObj c I p L u η n X0 (fun _ => 0) (fun _ => W) ν0 β0 := by
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
    unfold multiObj
    have hexp0 : Real.exp (∑ a : Fin 3, u a * ((0 : ℕ) : ℝ)) = 1 := by simp
    rw [hexp0, one_mul]
    have hV0 : f * (W.card : ℝ) * d ^ (2 * n * I.card) ≤ multiV c I p n X0 (fun _ => W) ν0 β0 := by
      unfold multiV
      have hrow : ∀ i ∈ X0, d ^ (2 * n * I.card) ≤
          ∏ j ∈ I, (β0 j * max 0 (colMean c j W (ν0 j) i - p j - β0 j)) ^ n := by
        intro i hi
        have hcol : ∀ j ∈ I, d ^ (2 * n) ≤ (β0 j * max 0 (colMean c j W (ν0 j) i - p j - β0 j)) ^ n := by
          intro j hj
          have hmean : colMean c j W (ν0 j) i = ((colorNbhd c W j i).card : ℝ) / (W.card : ℝ) := by
            unfold colMean adjInd colorNbhd
            have : ∑ y ∈ W, ν0 j y * (if y ≠ i ∧ c i y = j then (1 : ℝ) else 0) =
                ∑ y ∈ W.filter (fun y => y ≠ i ∧ c i y = j), (1 / (W.card : ℝ)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun y hy => ?_
              by_cases hc : y ≠ i ∧ c i y = j <;> simp [ν0, hj, hy, hc]
            rw [this, Finset.sum_const, nsmul_eq_mul]; ring
          have hm_ge : p j + 2 * d ≤ colMean c j W (ν0 j) i := by
            rw [hmean, le_div_iff₀ hWpos]; exact hdeg i hi j hj
          have hz_ge : d ≤ max 0 (colMean c j W (ν0 j) i - p j - β0 j) :=
            le_trans (by dsimp [β0]; linarith) (le_max_right 0 _)
          have hmul : d ^ 2 ≤ β0 j * max 0 (colMean c j W (ν0 j) i - p j - β0 j) := by
            dsimp [β0]; rw [sq]; exact mul_le_mul_of_nonneg_left hz_ge (le_of_lt hd0)
          calc d ^ (2 * n) = (d ^ 2) ^ n := pow_mul d 2 n
            _ ≤ (β0 j * max 0 (colMean c j W (ν0 j) i - p j - β0 j)) ^ n :=
                pow_le_pow_left₀ (by positivity) hmul n
        calc d ^ (2 * n * I.card) = (d ^ (2 * n)) ^ I.card := pow_mul d (2 * n) I.card
          _ = ∏ _j ∈ I, d ^ (2 * n) := by rw [Finset.prod_const]
          _ ≤ ∏ j ∈ I, (β0 j * max 0 (colMean c j W (ν0 j) i - p j - β0 j)) ^ n :=
              Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (le_of_lt hd0) _) hcol
      calc f * (W.card : ℝ) * d ^ (2 * n * I.card)
          ≤ (X0.card : ℝ) * d ^ (2 * n * I.card) := mul_le_mul_of_nonneg_right hX0f (by positivity)
        _ = ∑ _i ∈ X0, d ^ (2 * n * I.card) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ X0, ∏ j ∈ I, (β0 j * max 0 (colMean c j W (ν0 j) i - p j - β0 j)) ^ n :=
            Finset.sum_le_sum hrow
    have hprod0 : ∏ j ∈ I, (∑ y ∈ W, (ν0 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
        ((W.card : ℝ)) ^ (-η) = (W.card : ℝ) ^ (∑ j ∈ I, (L j - η)) := by
      have hterm : ∀ j ∈ I, (∑ y ∈ W, (ν0 j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
          ((W.card : ℝ)) ^ (-η) = (W.card : ℝ) ^ (L j - η) := by
        intro j hj
        have hnLj : 0 < (n : ℝ) - L j := sub_pos.mpr (hL j hj).2
        set qj : ℝ := (n : ℝ) / ((n : ℝ) - L j)
        have hqj1 : 1 < qj := by dsimp [qj]; rw [one_lt_div hnLj]; linarith [(hL j hj).1]
        have hsum : ∑ y ∈ W, (ν0 j y) ^ qj = (W.card : ℝ) ^ (1 - qj) := by
          have : ∑ y ∈ W, (ν0 j y) ^ qj = ∑ _y ∈ W, (1 / (W.card : ℝ)) ^ qj :=
            Finset.sum_congr rfl fun y hy => by simp [ν0, hj, hy]
          have hexp : (1 : ℝ) + -qj = 1 - qj := by ring
          rw [this, Finset.sum_const, nsmul_eq_mul, one_div, Real.inv_rpow (le_of_lt hWpos),
            ← Real.rpow_neg (le_of_lt hWpos), ← Real.rpow_one_add' (le_of_lt hWpos) (by linarith), hexp]
        rw [hsum, ← Real.rpow_mul (le_of_lt hWpos), ← Real.rpow_add hWpos]
        congr 1; dsimp [qj]; field_simp [ne_of_gt hnLj]; ring
      rw [Finset.prod_congr rfl hterm, Real.rpow_sum_of_pos hWpos]
    rw [hprod0, Real.rpow_add hWpos, Real.rpow_one]
    have hWpow_nn : 0 ≤ (W.card : ℝ) ^ (∑ j ∈ I, (L j - η)) := Real.rpow_nonneg (le_of_lt hWpos) _
    nlinarith [hV0]
  have hM_ge : f * d ^ (2 * n * I.card) * (W.card : ℝ) ^ (1 + ∑ j ∈ I, (L j - η)) ≤
      multiObj c I p L u η n X h S ν β :=
    le_trans hinit_le (hglob X0 (fun _ => W) (fun _ => 0) (fun _ => W) ν0 β0
      (MultiWalk.nil hX0ne) (fun _ _ => ⟨Finset.Subset.refl W, hW⟩) hdom0)
  have hM_pos : 0 < multiObj c I p L u η n X h S ν β := by
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
    exact lt_of_lt_of_le (by positivity) hM_ge
  have hV_pos : 0 < multiV c I p n X S ν β := by
    by_contra hle; push Not at hle
    have hV0 : multiV c I p n X S ν β = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ =>
      Finset.prod_nonneg fun j _ => pow_nonneg (mul_nonneg (hxB_spec.1.2.2.2 j).1 (le_max_left _ _)) n)
    unfold multiObj at hM_pos; rw [hV0, mul_zero, zero_mul] at hM_pos
    exact lt_irrefl 0 hM_pos
  have hβ_bounds : ∀ j ∈ I, 0 < β j ∧ β j < 1 - p j := by
    intro j hj
    have hex : ∃ i ∈ X, 0 < (β j * max 0 (colMean c j (S j) (ν j) i - p j - β j)) ^ n := by
      by_contra hall; push Not at hall
      have hV0 : multiV c I p n X S ν β ≤ 0 := Finset.sum_nonpos fun i hi => by
        have hterm0 : (β j * max 0 (colMean c j (S j) (ν j) i - p j - β j)) ^ n = 0 :=
          le_antisymm (hall i hi) (pow_nonneg (mul_nonneg (hxB_spec.1.2.2.2 j).1 (le_max_left _ _)) n)
        rw [Finset.prod_eq_zero hj hterm0]
      linarith
    obtain ⟨i, _, hpos_ij⟩ := hex
    have hbase : 0 < β j * max 0 (colMean c j (S j) (ν j) i - p j - β j) := by
      by_contra hle; push Not at hle
      have h0 : β j * max 0 (colMean c j (S j) (ν j) i - p j - β j) = 0 :=
        le_antisymm hle (mul_nonneg (hxB_spec.1.2.2.2 j).1 (le_max_left _ _))
      rw [h0, zero_pow (Nat.ne_of_gt hn0)] at hpos_ij; exact lt_irrefl 0 hpos_ij
    have hβpos : 0 < β j := by
      by_contra hle; push Not at hle
      have h0 : β j = 0 := le_antisymm hle (hxB_spec.1.2.2.2 j).1
      rw [h0, zero_mul] at hbase; exact lt_irrefl 0 hbase
    have hmax_pos : 0 < max 0 (colMean c j (S j) (ν j) i - p j - β j) := by
      by_contra hle; push Not at hle
      have h0 : max 0 (colMean c j (S j) (ν j) i - p j - β j) = 0 := le_antisymm hle (le_max_left _ _)
      rw [h0, mul_zero] at hbase; exact lt_irrefl 0 hbase
    have hz_pos : 0 < colMean c j (S j) (ν j) i - p j - β j := by
      by_contra hle; push Not at hle
      rw [max_eq_left hle] at hmax_pos; exact lt_irrefl 0 hmax_pos
    have hm_le1 : colMean c j (S j) (ν j) i ≤ 1 := by
      unfold colMean adjInd
      calc ∑ y ∈ S j, ν j y * (if y ≠ i ∧ c i y = j then (1 : ℝ) else 0)
          ≤ ∑ y ∈ S j, ν j y := Finset.sum_le_sum fun y _ => by
            split_ifs <;> linarith [(hxB_spec.1.1 j y).1]
        _ = 1 := (hxB_spec.1.2.1 j hj).1
    exact ⟨hβpos, by linarith⟩
  have hν_pos : ∀ j ∈ I, ∀ y ∈ S j, 0 < ν j y := by
    intro j hj y0 hy0
    by_contra hle; push Not at hle
    have hy0_zero : ν j y0 = 0 := le_antisymm hle (hxB_spec.1.1 j y0).1
    set S' : Fin 3 → Finset (Fin N) := Function.update S j ((S j).erase y0)
    have hS'_ne : ((S j).erase y0).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have h1 : ∑ y ∈ S j, ν j y = ν j y0 := by
        rw [← Finset.add_sum_erase _ _ hy0, hem, Finset.sum_empty, add_zero]
      rw [(hxB_spec.1.2.1 j hj).1, hy0_zero] at h1; norm_num at h1
    have hS'_sub : ∀ m ∈ I, S' m ⊆ Y m ∧ (S' m).Nonempty := fun m hm => by
      by_cases hmj : m = j
      · subst hmj; simp only [S', Function.update_self]
        exact ⟨(Finset.erase_subset _ _).trans (hvalidB.2 m hm).1, hS'_ne⟩
      · simp only [S', Function.update_of_ne hmj]; exact hvalidB.2 m hm
    have hdom' : (ν, β) ∈ multiDom I S' := by
      refine ⟨hxB_spec.1.1, fun m hm => ?_, hxB_spec.1.2.2.1, hxB_spec.1.2.2.2⟩
      by_cases hmj : m = j
      · subst hmj; simp only [S', Function.update_self]
        refine ⟨?_, fun y hy => ?_⟩
        · have hsum := Finset.add_sum_erase (S m) (fun y => ν m y) hy0
          rw [hy0_zero, zero_add, (hxB_spec.1.2.1 m hm).1] at hsum; exact hsum
        · by_cases hyy0 : y = y0
          · subst hyy0; exact hy0_zero
          · exact (hxB_spec.1.2.1 m hm).2 y fun hmem => hy (Finset.mem_erase.mpr ⟨hyy0, hmem⟩)
      · simp only [S', Function.update_of_ne hmj]; exact hxB_spec.1.2.1 m hm
    have hV_eq : multiV c I p n X S' ν β = multiV c I p n X S ν β := by
      unfold multiV; refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun m _ => ?_
      by_cases hmj : m = j
      · subst hmj; simp only [S', Function.update_self, colMean]
        have hsum := Finset.add_sum_erase (S m) (fun y => ν m y * adjInd c m i y) hy0
        rw [hy0_zero, zero_mul, zero_add] at hsum; rw [hsum]
      · simp [S', Function.update_of_ne hmj]
    have hlq_eq : ∀ m ∈ I, ∑ y ∈ S' m, (ν m y) ^ ((n : ℝ) / ((n : ℝ) - L m)) =
        ∑ y ∈ S m, (ν m y) ^ ((n : ℝ) / ((n : ℝ) - L m)) := fun m hm => by
      by_cases hmj : m = j
      · subst hmj; simp only [S', Function.update_self]
        have hqm_pos : 0 < (n : ℝ) / ((n : ℝ) - L m) :=
          div_pos (lt_trans (hL m hm).1 (hL m hm).2) (sub_pos.mpr (hL m hm).2)
        have hsum := Finset.add_sum_erase (S m) (fun y => (ν m y) ^ ((n : ℝ) / ((n : ℝ) - L m))) hy0
        rw [hy0_zero, Real.zero_rpow (ne_of_gt hqm_pos), zero_add] at hsum; exact hsum
      · simp [S', Function.update_of_ne hmj]
    have hcard_lt : ((S' j).card : ℝ) < ((S j).card : ℝ) := by
      simp only [S', Function.update_self]
      exact_mod_cast Finset.card_erase_lt_of_mem hy0
    have hS'j_pos : (0 : ℝ) < (S' j).card := by
      simp only [S', Function.update_self]; exact_mod_cast hS'_ne.card_pos
    have hpow_gt : ((S j).card : ℝ) ^ (-η) < ((S' j).card : ℝ) ^ (-η) :=
      (Real.rpow_lt_rpow_iff_of_neg (lt_trans hS'j_pos hcard_lt) hS'j_pos (neg_lt_zero.mpr hη)).mpr hcard_lt
    have hM_lt : multiObj c I p L u η n X h S ν β < multiObj c I p L u η n X h S' ν β := by
      unfold multiObj; rw [hV_eq]
      have hpre_pos : 0 < Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) * multiV c I p n X S ν β :=
        mul_pos (Real.exp_pos _) hV_pos
      refine mul_lt_mul_of_pos_left ?_ hpre_pos
      rw [← Finset.mul_prod_erase I _ hj, ← Finset.mul_prod_erase I _ hj]
      have hrest_eq : ∏ m ∈ I.erase j,
          (∑ y ∈ S' m, (ν m y) ^ ((n : ℝ) / ((n : ℝ) - L m))) ^ (-((n : ℝ) - L m)) * ((S' m).card : ℝ) ^ (-η) =
          ∏ m ∈ I.erase j,
          (∑ y ∈ S m, (ν m y) ^ ((n : ℝ) / ((n : ℝ) - L m))) ^ (-((n : ℝ) - L m)) * ((S m).card : ℝ) ^ (-η) := by
        refine Finset.prod_congr rfl fun m hm => ?_
        have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
        have hmI : m ∈ I := (Finset.mem_erase.mp hm).2
        simp [S', Function.update_of_ne hmj]
      rw [hrest_eq, hlq_eq j hj]
      have hrest_pos : 0 < ∏ m ∈ I.erase j,
          (∑ y ∈ S m, (ν m y) ^ ((n : ℝ) / ((n : ℝ) - L m))) ^ (-((n : ℝ) - L m)) * ((S m).card : ℝ) ^ (-η) :=
        Finset.prod_pos fun m hm => by
          have hmI : m ∈ I := (Finset.mem_erase.mp hm).2
          have hqm : 0 < (n : ℝ) / ((n : ℝ) - L m) :=
            div_pos (lt_trans (hL m hmI).1 (hL m hmI).2) (sub_pos.mpr (hL m hmI).2)
          have hls := lq_sum_pos (hvalidB.2 m hmI).2 (fun y _ => (hxB_spec.1.1 m y).1) (hxB_spec.1.2.1 m hmI).1 hqm
          have hcm : (0 : ℝ) < (S m).card := by exact_mod_cast (hvalidB.2 m hmI).2.card_pos
          exact mul_pos (Real.rpow_pos_of_pos hls _) (Real.rpow_pos_of_pos hcm _)
      have hqj : 0 < (n : ℝ) / ((n : ℝ) - L j) :=
        div_pos (lt_trans (hL j hj).1 (hL j hj).2) (sub_pos.mpr (hL j hj).2)
      have hlq_pos : 0 < (∑ y ∈ S j, (ν j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) :=
        Real.rpow_pos_of_pos (lq_sum_pos (hvalidB.2 j hj).2 (fun y _ => (hxB_spec.1.1 j y).1)
          (hxB_spec.1.2.1 j hj).1 hqj) _
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow_gt hlq_pos) hrest_pos
    have hM_le := hglob X Y h S' ν β hvalidB.1 hS'_sub hdom'
    linarith
  exact ⟨X, Y, h, S, ν, β, hvalidB.1, hvalidB.2, hxB_spec.1, hV_pos, hβ_bounds, hν_pos, hM_ge, hglob⟩

private lemma multi_col_pert_bound
    {X0 W : Finset (Fin N)}
    {X : Finset (Fin N)} {Y : Fin 3 → Finset (Fin N)} {h : Fin 3 → ℕ}
    {S : Fin 3 → Finset (Fin N)} {ν : Fin 3 → Fin N → ℝ} {β : Fin 3 → ℝ}
    (hL : ∀ j ∈ I, 0 < L j ∧ L j < (n : ℝ)) (_hη : 0 < η)
    (hS : ∀ j ∈ I, S j ⊆ Y j ∧ (S j).Nonempty)
    (hdom : (ν, β) ∈ multiDom I S) (hV_pos : 0 < multiV c I p n X S ν β)
    (_hβpos : ∀ j ∈ I, 0 < β j)
    (hglob : ∀ (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)) (h' : Fin 3 → ℕ)
      (S' : Fin 3 → Finset (Fin N)) (ν' : Fin 3 → Fin N → ℝ) (β' : Fin 3 → ℝ),
      MultiWalk c I X0 (fun _ => W) h' X' Y' →
      (∀ j ∈ I, S' j ⊆ Y' j ∧ (S' j).Nonempty) →
      (ν', β') ∈ multiDom I S' →
      multiObj c I p L u η n X' h' S' ν' β' ≤ multiObj c I p L u η n X h S ν β)
    {X' : Finset (Fin N)} {Y' : Fin 3 → Finset (Fin N)} {h' : Fin 3 → ℕ}
    (hw' : MultiWalk c I X0 (fun _ => W) h' X' Y') (_hX'sub : X' ⊆ X)
    {T : Fin 3 → Finset (Fin N)} (hTsub : ∀ j ∈ I, T j ⊆ Y' j ∧ T j ⊆ S j ∧ (T j).Nonempty)
    {w : Fin 3 → Fin N → ℝ} (hwpos : ∀ j ∈ I, ∀ y ∈ T j, 0 < w j y) :
    let V := multiV c I p n X S ν β
    let G0 := X.filter fun i => ∀ j ∈ I, 0 < colMean c j (S j) (ν j) i - p j - β j
    let μ : Fin N → ℝ := fun i => (∏ j ∈ I, (β j * max 0 (colMean c j (S j) (ν j) i - p j - β j)) ^ n) / V
    Real.exp ((∑ a : Fin 3, u a * (h' a : ℝ)) - (∑ a : Fin 3, u a * (h a : ℝ))) *
      (∑ i ∈ G0 ∩ X', μ i * ∏ j ∈ I,
        (max 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) /
          (colMean c j (S j) (ν j) i - p j - β j)) ^ n) ≤
      ∏ j ∈ I, ((∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) /
                (∑ y ∈ S j, (ν j y) ^ ((n : ℝ) / ((n : ℝ) - L j)))) ^ ((n : ℝ) - L j) *
               (((T j).card : ℝ) / ((S j).card : ℝ)) ^ η := by
  intro V G0 μ
  let Z : Fin 3 → ℝ := fun j => ∑ y ∈ T j, w j y
  have hZpos : ∀ j ∈ I, 0 < Z j := fun j hj =>
    Finset.sum_pos (fun y hy => hwpos j hj y hy) (hTsub j hj).2.2
  let ν' : Fin 3 → Fin N → ℝ := fun j y => if j ∈ I ∧ y ∈ T j then w j y / Z j else 0
  have hdom' : (ν', β) ∈ multiDom I T := by
    refine ⟨fun j y => ?_, fun j hj => ?_, fun j hj y => by simp [ν', hj], hdom.2.2.2⟩
    · dsimp [ν']; split_ifs with h1
      · have hwle : w j y ≤ Z j := Finset.single_le_sum (fun z hz => le_of_lt (hwpos j h1.1 z hz)) h1.2
        exact ⟨div_nonneg (le_of_lt (hwpos j h1.1 y h1.2)) (le_of_lt (hZpos j h1.1)),
          (div_le_one (hZpos j h1.1)).mpr hwle⟩
      · exact ⟨le_refl 0, zero_le_one⟩
    · refine ⟨?_, fun y hy => by simp [ν', hy]⟩
      have h1 : ∑ y ∈ T j, ν' j y = (∑ y ∈ T j, w j y) / Z j := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y hy => by simp [ν', hj, hy]
      rw [h1]; exact div_self (ne_of_gt (hZpos j hj))
  have hMle := hglob X' Y' h' T ν' β hw' (fun j hj => ⟨(hTsub j hj).1, (hTsub j hj).2.2⟩) hdom'
  have hV'_ge : (∏ j ∈ I, (Z j) ^ (-((n : ℝ)))) *
      (V * ∑ i ∈ G0 ∩ X', μ i * ∏ j ∈ I,
        (max 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) /
          (colMean c j (S j) (ν j) i - p j - β j)) ^ n) ≤ multiV c I p n X' T ν' β := by
    have hV'_sub : ∑ i ∈ G0 ∩ X', ∏ j ∈ I, (β j * max 0 (colMean c j (T j) (ν' j) i - p j - β j)) ^ n ≤
        multiV c I p n X' T ν' β :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right) fun _ _ _ =>
        Finset.prod_nonneg fun j _ => pow_nonneg (mul_nonneg (hdom.2.2.2 j).1 (le_max_left _ _)) n
    suffices heq : (∏ j ∈ I, (Z j) ^ (-((n : ℝ)))) *
        (V * ∑ i ∈ G0 ∩ X', μ i * ∏ j ∈ I,
          (max 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) /
            (colMean c j (S j) (ν j) i - p j - β j)) ^ n) =
        ∑ i ∈ G0 ∩ X', ∏ j ∈ I, (β j * max 0 (colMean c j (T j) (ν' j) i - p j - β j)) ^ n by
      linarith
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiG0 : i ∈ G0 := (Finset.mem_inter.mp hi).1
    have hzpos : ∀ j ∈ I, 0 < colMean c j (S j) (ν j) i - p j - β j := (Finset.mem_filter.mp hiG0).2
    have hμV : V * μ i = ∏ j ∈ I, (β j * (colMean c j (S j) (ν j) i - p j - β j)) ^ n := by
      dsimp [μ]; rw [mul_div_cancel₀ _ (ne_of_gt hV_pos)]
      refine Finset.prod_congr rfl fun j hj => by rw [max_eq_right (le_of_lt (hzpos j hj))]
    have hZprod : ∏ j ∈ I, (Z j) ^ (-((n : ℝ))) = ∏ j ∈ I, ((Z j)⁻¹) ^ n := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Real.rpow_neg (le_of_lt (hZpos j hj)), Real.rpow_natCast, inv_pow]
    rw [← mul_assoc V (μ i), hμV, hZprod, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [← mul_pow, ← mul_pow]
    congr 1
    have hlin : colMean c j (T j) (ν' j) i - p j - β j =
        (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) / Z j := by
      unfold colMean
      have h1 : ∑ y ∈ T j, ν' j y * adjInd c j i y = (∑ y ∈ T j, w j y * adjInd c j i y) / Z j := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y hy => by simp [ν', hj, hy]; ring
      have h2 : ∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j) =
          (∑ y ∈ T j, w j y * adjInd c j i y) - (p j + β j) * Z j := by
        dsimp [Z]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1, h2]; field_simp [ne_of_gt (hZpos j hj)]; ring
    have hmax_div : max 0 ((∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) / Z j) =
        max 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) / Z j := by
      rcases le_total 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) with h | h
      · rw [max_eq_right h, max_eq_right (div_nonneg h (le_of_lt (hZpos j hj)))]
      · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h (le_of_lt (hZpos j hj))), zero_div]
    rw [hlin, hmax_div]
    have hzj := ne_of_gt (hzpos j hj)
    have hZj := ne_of_gt (hZpos j hj)
    field_simp [hzj, hZj]
  have hcol_eq : ∀ j ∈ I,
      (∑ y ∈ T j, (ν' j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) =
      (Z j) ^ (n : ℝ) * (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) := by
    intro j hj
    set qj : ℝ := (n : ℝ) / ((n : ℝ) - L j)
    have hnLj : 0 < (n : ℝ) - L j := sub_pos.mpr (hL j hj).2
    have hsum : ∑ y ∈ T j, (ν' j y) ^ qj = (Z j) ^ (-qj) * ∑ y ∈ T j, (w j y) ^ qj := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
      simp only [ν', hj, hy, and_self, ↓reduceIte]
      rw [Real.div_rpow (le_of_lt (hwpos j hj y hy)) (le_of_lt (hZpos j hj)),
        Real.rpow_neg (le_of_lt (hZpos j hj))]; ring
    have hwsum_pos : 0 < ∑ y ∈ T j, (w j y) ^ qj :=
      Finset.sum_pos (fun y hy => Real.rpow_pos_of_pos (hwpos j hj y hy) qj) (hTsub j hj).2.2
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (le_of_lt (hZpos j hj)) _) (le_of_lt hwsum_pos),
      ← Real.rpow_mul (le_of_lt (hZpos j hj))]
    congr 2; dsimp [qj]; field_simp [ne_of_gt hnLj]
  unfold multiObj at hMle
  have hprod_pos_S : 0 < ∏ j ∈ I, (∑ y ∈ S j, (ν j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
      ((S j).card : ℝ) ^ (-η) :=
    Finset.prod_pos fun j hj => by
      have hqj : 0 < (n : ℝ) / ((n : ℝ) - L j) := div_pos (lt_trans (hL j hj).1 (hL j hj).2) (sub_pos.mpr (hL j hj).2)
      have hls := lq_sum_pos (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 hqj
      have hcs : (0 : ℝ) < (S j).card := by exact_mod_cast (hS j hj).2.card_pos
      exact mul_pos (Real.rpow_pos_of_pos hls _) (Real.rpow_pos_of_pos hcs _)
  have hprod_pos_T : 0 < ∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
      ((T j).card : ℝ) ^ (-η) :=
    Finset.prod_pos fun j hj => by
      have hlt := Finset.sum_pos (fun y hy => Real.rpow_pos_of_pos (hwpos j hj y hy) ((n : ℝ) / ((n : ℝ) - L j))) (hTsub j hj).2.2
      have hct : (0 : ℝ) < (T j).card := by exact_mod_cast (hTsub j hj).2.2.card_pos
      exact mul_pos (Real.rpow_pos_of_pos hlt _) (Real.rpow_pos_of_pos hct _)
  have hprod_T_rew : ∏ j ∈ I, (∑ y ∈ T j, (ν' j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) *
      ((T j).card : ℝ) ^ (-η) =
      (∏ j ∈ I, (Z j) ^ (n : ℝ)) *
      ∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((T j).card : ℝ) ^ (-η) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => by rw [hcol_eq j hj]; ring
  rw [hprod_T_rew] at hMle
  have hZcancel : (∏ j ∈ I, (Z j) ^ (-((n : ℝ)))) * (∏ j ∈ I, (Z j) ^ (n : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j hj => by rw [← Real.rpow_add (hZpos j hj), neg_add_cancel, Real.rpow_zero]
  have hcomb : Real.exp (∑ a : Fin 3, u a * (h' a : ℝ)) *
      (V * ∑ i ∈ G0 ∩ X', μ i * ∏ j ∈ I,
        (max 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) /
          (colMean c j (S j) (ν j) i - p j - β j)) ^ n) *
      (∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((T j).card : ℝ) ^ (-η)) ≤
      Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) * V *
      (∏ j ∈ I, (∑ y ∈ S j, (ν j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((S j).card : ℝ) ^ (-η)) := by
    have hZprod_pos : 0 < ∏ j ∈ I, (Z j) ^ (n : ℝ) := Finset.prod_pos fun j hj => Real.rpow_pos_of_pos (hZpos j hj) _
    have h1 := mul_le_mul_of_nonneg_left hV'_ge (le_of_lt (Real.exp_pos (∑ a : Fin 3, u a * (h' a : ℝ))))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos hZprod_pos hprod_pos_T))
    have h3 := le_trans h2 hMle
    have hlhs : Real.exp (∑ a : Fin 3, u a * (h' a : ℝ)) *
        ((∏ j ∈ I, (Z j) ^ (-((n : ℝ)))) *
          (V * ∑ i ∈ G0 ∩ X', μ i * ∏ j ∈ I,
            (max 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) /
              (colMean c j (S j) (ν j) i - p j - β j)) ^ n)) *
        ((∏ j ∈ I, (Z j) ^ (n : ℝ)) *
          ∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((T j).card : ℝ) ^ (-η)) =
        Real.exp (∑ a : Fin 3, u a * (h' a : ℝ)) *
        (V * ∑ i ∈ G0 ∩ X', μ i * ∏ j ∈ I,
          (max 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) /
            (colMean c j (S j) (ν j) i - p j - β j)) ^ n) *
        (∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((T j).card : ℝ) ^ (-η)) := by
      have : (∏ j ∈ I, (Z j) ^ (-((n : ℝ)))) * (∏ j ∈ I, (Z j) ^ (n : ℝ)) = 1 := hZcancel
      linear_combination (Real.exp (∑ a : Fin 3, u a * (h' a : ℝ)) *
        (V * ∑ i ∈ G0 ∩ X', μ i * ∏ j ∈ I,
          (max 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) /
            (colMean c j (S j) (ν j) i - p j - β j)) ^ n) *
        (∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((T j).card : ℝ) ^ (-η))) * this
    linarith
  have hden_pos : 0 < Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) * V *
      (∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((T j).card : ℝ) ^ (-η)) :=
    mul_pos (mul_pos (Real.exp_pos _) hV_pos) hprod_pos_T
  have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hden_pos)
  have hlhs_simp : Real.exp (∑ a : Fin 3, u a * (h' a : ℝ)) *
      (V * ∑ i ∈ G0 ∩ X', μ i * ∏ j ∈ I,
        (max 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) /
          (colMean c j (S j) (ν j) i - p j - β j)) ^ n) *
      (∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((T j).card : ℝ) ^ (-η)) /
      (Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) * V *
        (∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((T j).card : ℝ) ^ (-η))) =
      Real.exp ((∑ a : Fin 3, u a * (h' a : ℝ)) - (∑ a : Fin 3, u a * (h a : ℝ))) *
      (∑ i ∈ G0 ∩ X', μ i * ∏ j ∈ I,
        (max 0 (∑ y ∈ T j, w j y * (adjInd c j i y - p j - β j)) /
          (colMean c j (S j) (ν j) i - p j - β j)) ^ n) := by
    rw [Real.exp_sub]
    have hE0 : Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hVn : V ≠ 0 := ne_of_gt hV_pos
    have hPn : (∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((T j).card : ℝ) ^ (-η)) ≠ 0 :=
      ne_of_gt hprod_pos_T
    field_simp [hE0, hVn, hPn]
  have hrhs_simp : Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) * V *
      (∏ j ∈ I, (∑ y ∈ S j, (ν j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((S j).card : ℝ) ^ (-η)) /
      (Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) * V *
        (∏ j ∈ I, (∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) ^ (-((n : ℝ) - L j)) * ((T j).card : ℝ) ^ (-η))) =
      ∏ j ∈ I, ((∑ y ∈ T j, (w j y) ^ ((n : ℝ) / ((n : ℝ) - L j))) /
                (∑ y ∈ S j, (ν j y) ^ ((n : ℝ) / ((n : ℝ) - L j)))) ^ ((n : ℝ) - L j) *
               (((T j).card : ℝ) / ((S j).card : ℝ)) ^ η := by
    rw [mul_div_mul_left _ _ (ne_of_gt (mul_pos (Real.exp_pos _) hV_pos)), ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    set qj : ℝ := (n : ℝ) / ((n : ℝ) - L j)
    have hqj : 0 < qj := div_pos (lt_trans (hL j hj).1 (hL j hj).2) (sub_pos.mpr (hL j hj).2)
    have hls : 0 < ∑ y ∈ S j, (ν j y) ^ qj := lq_sum_pos (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 hqj
    have hlt : 0 < ∑ y ∈ T j, (w j y) ^ qj := Finset.sum_pos (fun y hy => Real.rpow_pos_of_pos (hwpos j hj y hy) qj) (hTsub j hj).2.2
    have hcs : (0 : ℝ) < (S j).card := by exact_mod_cast (hS j hj).2.card_pos
    have hct : (0 : ℝ) < (T j).card := by exact_mod_cast (hTsub j hj).2.2.card_pos
    rw [Real.div_rpow (le_of_lt hlt) (le_of_lt hls), Real.div_rpow (le_of_lt hct) (le_of_lt hcs),
      Real.rpow_neg (le_of_lt hls), Real.rpow_neg (le_of_lt hlt),
      Real.rpow_neg (le_of_lt hcs), Real.rpow_neg (le_of_lt hct)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hls _), ne_of_gt (Real.rpow_pos_of_pos hlt _),
      ne_of_gt (Real.rpow_pos_of_pos hcs _), ne_of_gt (Real.rpow_pos_of_pos hct _)]
  rw [hlhs_simp, hrhs_simp] at hdiv; exact hdiv

private lemma single_col_var_and_supp
    {X0 W : Finset (Fin N)}
    {X : Finset (Fin N)} {Y : Fin 3 → Finset (Fin N)} {h : Fin 3 → ℕ}
    {S : Fin 3 → Finset (Fin N)} {ν : Fin 3 → Fin N → ℝ} {β : Fin 3 → ℝ}
    (hL : ∀ j ∈ I, 0 < L j ∧ L j < (n : ℝ)) (hη : 0 < η) (hn3 : 3 ≤ n)
    (hw : MultiWalk c I X0 (fun _ => W) h X Y)
    (hS : ∀ j ∈ I, S j ⊆ Y j ∧ (S j).Nonempty)
    (hdom : (ν, β) ∈ multiDom I S) (hV_pos : 0 < multiV c I p n X S ν β)
    (hβpos : ∀ j ∈ I, 0 < β j) (hνpos : ∀ j ∈ I, ∀ y ∈ S j, 0 < ν j y)
    (hglob : ∀ (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)) (h' : Fin 3 → ℕ)
      (S' : Fin 3 → Finset (Fin N)) (ν' : Fin 3 → Fin N → ℝ) (β' : Fin 3 → ℝ),
      MultiWalk c I X0 (fun _ => W) h' X' Y' →
      (∀ j ∈ I, S' j ⊆ Y' j ∧ (S' j).Nonempty) →
      (ν', β') ∈ multiDom I S' →
      multiObj c I p L u η n X' h' S' ν' β' ≤ multiObj c I p L u η n X h S ν β)
    {j : Fin 3} (hj : j ∈ I) :
    let V := multiV c I p n X S ν β
    let G0 := X.filter fun i => ∀ m ∈ I, 0 < colMean c m (S m) (ν m) i - p m - β m
    let μ : Fin N → ℝ := fun i => (∏ m ∈ I, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n) / V
    let q : ℝ := (n : ℝ) / ((n : ℝ) - L j)
    let lam : Fin N → ℝ := fun y => (ν j y) ^ q / ∑ z ∈ S j, (ν j z) ^ q
    let R : (Fin N → ℝ) → Fin N → ℝ := fun g i =>
      (∑ y ∈ S j, ν j y * g y * (adjInd c j i y - p j - β j)) / (colMean c j (S j) (ν j) i - p j - β j)
    (∀ g : Fin N → ℝ,
      (∑ i ∈ G0, μ i * R g i = ∑ y ∈ S j, lam y * g y) ∧
      (∑ i ∈ G0, μ i * (R g i) ^ 2 ≤
        ((q - 1) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * (g y) ^ 2) +
        (((n : ℝ) - q) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * g y) ^ 2)) ∧
    (∀ T : Finset (Fin N), T ⊆ S j → T.Nonempty →
      ∑ y ∈ T, lam y ≤ ((T.card : ℝ) / ((S j).card : ℝ)) ^ (η / L j)) := by
  intro V G0 μ q lam R
  have hnL : 0 < (n : ℝ) - L j := sub_pos.mpr (hL j hj).2
  have hqpos : 0 < q := div_pos (lt_trans (hL j hj).1 (hL j hj).2) hnL
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div hnL]; linarith [(hL j hj).1]
  have hnq : ((n : ℝ) - L j) * q = (n : ℝ) := by dsimp [q]; field_simp [ne_of_gt hnL]
  have hlam_den : 0 < ∑ z ∈ S j, (ν j z) ^ q :=
    lq_sum_pos (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 hqpos
  have hlam_sum : ∑ y ∈ S j, lam y = 1 := by
    dsimp [lam]; rw [← Finset.sum_div, div_self (ne_of_gt hlam_den)]
  have hlam_pos : ∀ y ∈ S j, 0 < lam y := fun y hy =>
    div_pos (Real.rpow_pos_of_pos (hνpos j hj y hy) q) hlam_den
  have hμ_nn : ∀ i ∈ G0, 0 ≤ μ i := fun i _ =>
    div_nonneg (Finset.prod_nonneg fun m _ => pow_nonneg (mul_nonneg (hdom.2.2.2 m).1 (le_max_left _ _)) n) (le_of_lt hV_pos)
  have hμ_sum : ∑ i ∈ G0, μ i = 1 := by
    dsimp [μ]; rw [← Finset.sum_div]
    have hV_eq : ∑ i ∈ G0, ∏ m ∈ I, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n = V := by
      dsimp [V, multiV, G0]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h1
      · rfl
      · push Not at h1; obtain ⟨m, hmI, hmle⟩ := h1
        symm; apply Finset.prod_eq_zero hmI
        rw [max_eq_left hmle, mul_zero, zero_pow (by omega)]
    rw [hV_eq, div_self (ne_of_gt hV_pos)]
  have hsingle : ∀ (T : Finset (Fin N)) (hTsub : T ⊆ S j) (hTne : T.Nonempty) (w : Fin N → ℝ),
      (∀ y ∈ T, 0 < w y) →
      ∑ i ∈ G0, μ i * (max 0 (∑ y ∈ T, w y * (adjInd c j i y - p j - β j)) /
        (colMean c j (S j) (ν j) i - p j - β j)) ^ n ≤
      ((∑ y ∈ T, (w y) ^ q) / (∑ y ∈ S j, (ν j y) ^ q)) ^ ((n : ℝ) - L j) *
        ((T.card : ℝ) / ((S j).card : ℝ)) ^ η := by
    intro T hTsub hTne w hwpos
    have hmp := multi_col_pert_bound c I p L u η n hL hη hS hdom hV_pos hβpos hglob hw
      (Finset.Subset.refl X) (T := Function.update S j T)
      (fun m hm => by
        by_cases hmj : m = j
        · subst hmj; simp only [Function.update_self]; exact ⟨hTsub.trans (hS m hm).1, hTsub, hTne⟩
        · simp only [Function.update_of_ne hmj]; exact ⟨(hS m hm).1, Finset.Subset.refl _, (hS m hm).2⟩)
      (w := Function.update ν j w)
      (fun m hm y hy => by
        by_cases hmj : m = j
        · subst hmj; simp only [Function.update_self] at hy ⊢; exact hwpos y hy
        · simp only [Function.update_of_ne hmj] at hy ⊢; exact hνpos m hm y hy)
    simp only [sub_self, Real.exp_zero, one_mul] at hmp
    have hG0inter : G0 ∩ X = G0 := Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
    rw [hG0inter] at hmp
    have hlhs_eq : ∀ i ∈ G0,
        ∏ m ∈ I, (max 0 (∑ y ∈ Function.update S j T m, Function.update ν j w m y * (adjInd c m i y - p m - β m)) /
          (colMean c m (S m) (ν m) i - p m - β m)) ^ n =
        (max 0 (∑ y ∈ T, w y * (adjInd c j i y - p j - β j)) /
          (colMean c j (S j) (ν j) i - p j - β j)) ^ n := by
      intro i hi
      rw [← Finset.mul_prod_erase I _ hj, Function.update_self, Function.update_self]
      have hrest : ∏ m ∈ I.erase j,
          (max 0 (∑ y ∈ Function.update S j T m, Function.update ν j w m y * (adjInd c m i y - p m - β m)) /
            (colMean c m (S m) (ν m) i - p m - β m)) ^ n = 1 := by
        refine Finset.prod_eq_one fun m hm => ?_
        have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
        have hmI : m ∈ I := (Finset.mem_erase.mp hm).2
        simp only [Function.update_of_ne hmj]
        have hzm : 0 < colMean c m (S m) (ν m) i - p m - β m := (Finset.mem_filter.mp hi).2 m hmI
        have hlin : ∑ y ∈ S m, ν m y * (adjInd c m i y - p m - β m) = colMean c m (S m) (ν m) i - p m - β m := by
          unfold colMean
          have : ∑ y ∈ S m, ν m y * (adjInd c m i y - p m - β m) =
              (∑ y ∈ S m, ν m y * adjInd c m i y) - (p m + β m) * ∑ y ∈ S m, ν m y := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [this, (hdom.2.1 m hmI).1]; ring
        rw [hlin, max_eq_right (le_of_lt hzm), div_self (ne_of_gt hzm), one_pow]
      rw [hrest, mul_one]
    have hrhs_eq : ∏ m ∈ I, ((∑ y ∈ Function.update S j T m, (Function.update ν j w m y) ^ ((n : ℝ) / ((n : ℝ) - L m))) /
        (∑ y ∈ S m, (ν m y) ^ ((n : ℝ) / ((n : ℝ) - L m)))) ^ ((n : ℝ) - L m) *
        (((Function.update S j T m).card : ℝ) / ((S m).card : ℝ)) ^ η =
        ((∑ y ∈ T, (w y) ^ q) / (∑ y ∈ S j, (ν j y) ^ q)) ^ ((n : ℝ) - L j) *
        ((T.card : ℝ) / ((S j).card : ℝ)) ^ η := by
      rw [← Finset.mul_prod_erase I _ hj, Function.update_self, Function.update_self]
      have hrest : ∏ m ∈ I.erase j, ((∑ y ∈ Function.update S j T m, (Function.update ν j w m y) ^ ((n : ℝ) / ((n : ℝ) - L m))) /
          (∑ y ∈ S m, (ν m y) ^ ((n : ℝ) / ((n : ℝ) - L m)))) ^ ((n : ℝ) - L m) *
          (((Function.update S j T m).card : ℝ) / ((S m).card : ℝ)) ^ η = 1 := by
        refine Finset.prod_eq_one fun m hm => ?_
        have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
        have hmI : m ∈ I := (Finset.mem_erase.mp hm).2
        simp only [Function.update_of_ne hmj]
        have hqm : 0 < (n : ℝ) / ((n : ℝ) - L m) := div_pos (lt_trans (hL m hmI).1 (hL m hmI).2) (sub_pos.mpr (hL m hmI).2)
        have hls := ne_of_gt (lq_sum_pos (hS m hmI).2 (fun y _ => (hdom.1 m y).1) (hdom.2.1 m hmI).1 hqm)
        have hcs : ((S m).card : ℝ) ≠ 0 := by exact_mod_cast (hS m hmI).2.card_pos.ne'
        rw [div_self hls, div_self hcs, Real.one_rpow, Real.one_rpow, mul_one]
      rw [hrest, mul_one]
    have hsum_eq : ∑ i ∈ G0, μ i * ∏ m ∈ I,
        (max 0 (∑ y ∈ Function.update S j T m, Function.update ν j w m y * (adjInd c m i y - p m - β m)) /
          (colMean c m (S m) (ν m) i - p m - β m)) ^ n =
        ∑ i ∈ G0, μ i * (max 0 (∑ y ∈ T, w y * (adjInd c j i y - p j - β j)) /
          (colMean c j (S j) (ν j) i - p j - β j)) ^ n :=
      Finset.sum_congr rfl fun i hi => by rw [hlhs_eq i hi]
    rw [hsum_eq, hrhs_eq] at hmp; exact hmp
  have hvar : ∀ g : Fin N → ℝ,
      (∑ i ∈ G0, μ i * R g i = ∑ y ∈ S j, lam y * g y) ∧
      (∑ i ∈ G0, μ i * (R g i) ^ 2 ≤
        ((q - 1) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * (g y) ^ 2) +
        (((n : ℝ) - q) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * g y) ^ 2) := by
    intro g
    let B : ℝ := 1 + (S j).sup' (hS j hj).2 (fun y => |g y|) +
      if hG0 : G0.Nonempty then G0.sup' hG0 (fun i => |R g i|) else 0
    have hBpos : 0 < B := by
      have h1 : 0 ≤ (S j).sup' (hS j hj).2 (fun y => |g y|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun y => |g y|) (hS j hj).2.choose_spec)
      have h2 : 0 ≤ (if hG0 : G0.Nonempty then G0.sup' hG0 (fun i => |R g i|) else 0) := by
        split_ifs with hG0
        · exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |R g i|) hG0.choose_spec)
        · exact le_refl 0
      dsimp [B]; linarith
    set δ : ℝ := 1 / (2 * B)
    have hδ : 0 < δ := by positivity
    have h1g : ∀ θ, |θ| < δ → ∀ y ∈ S j, 0 < 1 + θ * g y := fun θ hθ y hy => by
      have hgy : |g y| < B := by
        have h1 : |g y| ≤ (S j).sup' (hS j hj).2 (fun z => |g z|) := Finset.le_sup' (fun z => |g z|) hy
        have h2 : 0 ≤ (if hG0 : G0.Nonempty then G0.sup' hG0 (fun i => |R g i|) else 0) := by
          split_ifs with hG0
          · exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |R g i|) hG0.choose_spec)
          · exact le_refl 0
        dsimp [B]; linarith
      have hstr : |θ| * |g y| < 1 / 2 := by
        calc |θ| * |g y| < δ * B := by
              by_cases hgy0 : |g y| = 0
              · rw [hgy0, mul_zero]; positivity
              · have hgy_pos : 0 < |g y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hgy0)
                calc |θ| * |g y| < δ * |g y| := mul_lt_mul_of_pos_right hθ hgy_pos
                  _ ≤ δ * B := mul_le_mul_of_nonneg_left (le_of_lt hgy) (le_of_lt hδ)
          _ = 1 / 2 := by dsimp [δ]; field_simp [ne_of_gt hBpos]
      have hab : |θ * g y| < 1 / 2 := by rwa [abs_mul]
      linarith [(abs_lt.mp hab).1]
    have h1R : ∀ θ, |θ| < δ → ∀ i ∈ G0, 0 < 1 + θ * R g i := fun θ hθ i hi => by
      have hG0ne : G0.Nonempty := ⟨i, hi⟩
      have hRi : |R g i| < B := by
        have h1 : 0 ≤ (S j).sup' (hS j hj).2 (fun z => |g z|) :=
          le_trans (abs_nonneg _) (Finset.le_sup' (fun z => |g z|) (hS j hj).2.choose_spec)
        have h2 : |R g i| ≤ G0.sup' hG0ne (fun k => |R g k|) := Finset.le_sup' (fun k => |R g k|) hi
        dsimp [B]; rw [dite_eq_left hG0ne]; linarith
      have hstr : |θ| * |R g i| < 1 / 2 := by
        calc |θ| * |R g i| < δ * B := by
              by_cases hr0 : |R g i| = 0
              · rw [hr0, mul_zero]; positivity
              · have hr_pos : 0 < |R g i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hr0)
                calc |θ| * |R g i| < δ * |R g i| := mul_lt_mul_of_pos_right hθ hr_pos
                  _ ≤ δ * B := mul_le_mul_of_nonneg_left (le_of_lt hRi) (le_of_lt hδ)
          _ = 1 / 2 := by dsimp [δ]; field_simp [ne_of_gt hBpos]
      have hab : |θ * R g i| < 1 / 2 := by rwa [abs_mul]
      linarith [(abs_lt.mp hab).1]
    let A : ℝ → ℝ := fun θ => ∑ y ∈ S j, lam y * (1 + θ * g y) ^ q
    let f : ℝ → ℝ := fun θ => (A θ) ^ ((n : ℝ) - L j) - ∑ i ∈ G0, μ i * (1 + θ * R g i) ^ n
    have hApos : ∀ θ, |θ| < δ → 0 < A θ := fun θ hθ =>
      Finset.sum_pos (fun y hy => mul_pos (hlam_pos y hy) (Real.rpow_pos_of_pos (h1g θ hθ y hy) q)) (hS j hj).2
    have hA0 : A 0 = 1 := by dsimp [A]; simp [hlam_sum]
    have hf0 : f 0 = 0 := by dsimp [f]; rw [hA0, Real.one_rpow]; simp [hμ_sum]
    have hfge : ∀ θ, |θ| < δ → 0 ≤ f θ := fun θ hθ => by
      have hsp := hsingle (S j) (Finset.Subset.refl _) (hS j hj).2 (fun y => ν j y * (1 + θ * g y))
        (fun y hy => mul_pos (hνpos j hj y hy) (h1g θ hθ y hy))
      have hcard1 : ((S j).card : ℝ) / ((S j).card : ℝ) = 1 :=
        div_self (by exact_mod_cast (hS j hj).2.card_pos.ne')
      rw [hcard1, Real.one_rpow, mul_one] at hsp
      have hArhs : (∑ y ∈ S j, (ν j y * (1 + θ * g y)) ^ q) / (∑ y ∈ S j, (ν j y) ^ q) = A θ := by
        dsimp [A, lam]; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Real.mul_rpow (le_of_lt (hνpos j hj y hy)) (le_of_lt (h1g θ hθ y hy))]; ring
      have hlhs : ∑ i ∈ G0, μ i * (max 0 (∑ y ∈ S j, ν j y * (1 + θ * g y) * (adjInd c j i y - p j - β j)) /
          (colMean c j (S j) (ν j) i - p j - β j)) ^ n =
          ∑ i ∈ G0, μ i * (1 + θ * R g i) ^ n := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hzi : 0 < colMean c j (S j) (ν j) i - p j - β j := (Finset.mem_filter.mp hi).2 j hj
        have hlin : (∑ y ∈ S j, ν j y * (1 + θ * g y) * (adjInd c j i y - p j - β j)) /
            (colMean c j (S j) (ν j) i - p j - β j) = 1 + θ * R g i := by
          have hbase : ∑ y ∈ S j, ν j y * (adjInd c j i y - p j - β j) = colMean c j (S j) (ν j) i - p j - β j := by
            unfold colMean
            have : ∑ y ∈ S j, ν j y * (adjInd c j i y - p j - β j) =
                (∑ y ∈ S j, ν j y * adjInd c j i y) - (p j + β j) * ∑ y ∈ S j, ν j y := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
            rw [this, (hdom.2.1 j hj).1]; ring
          have hsplit : ∑ y ∈ S j, ν j y * (1 + θ * g y) * (adjInd c j i y - p j - β j) =
              (∑ y ∈ S j, ν j y * (adjInd c j i y - p j - β j)) +
              θ * (∑ y ∈ S j, ν j y * g y * (adjInd c j i y - p j - β j)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
          dsimp [R]; rw [hsplit, hbase, add_div, div_self (ne_of_gt hzi), mul_div_assoc]
        have hnum_pos : 0 ≤ ∑ y ∈ S j, ν j y * (1 + θ * g y) * (adjInd c j i y - p j - β j) := by
          have := mul_pos (h1R θ hθ i hi) hzi
          rw [← hlin, div_mul_cancel₀ _ (ne_of_gt hzi)] at this; exact le_of_lt this
        rw [max_eq_right hnum_pos, hlin]
      rw [hArhs, hlhs] at hsp; dsimp [f]; linarith
    let A' : ℝ → ℝ := fun θ => q * ∑ y ∈ S j, lam y * g y * (1 + θ * g y) ^ (q - 1)
    let f' : ℝ → ℝ := fun θ => ((n : ℝ) - L j) * (A θ) ^ ((n : ℝ) - L j - 1) * A' θ -
      (n : ℝ) * ∑ i ∈ G0, μ i * R g i * (1 + θ * R g i) ^ (n - 1)
    have hAd : ∀ θ, |θ| < δ → HasDerivAt A (A' θ) θ := fun θ hθ => by
      have hterm : ∀ y ∈ S j, HasDerivAt (fun t => lam y * (1 + t * g y) ^ q)
          (lam y * (q * (1 + θ * g y) ^ (q - 1) * g y)) θ := fun y hy => by
        have hlin : HasDerivAt (fun t => 1 + t * g y) (g y) θ := by
          have hraw := (hasDerivAt_const θ (1 : ℝ)).add ((hasDerivAt_id θ).mul_const (g y))
          have hder : g y = 0 + 1 * g y := by ring
          rw [hder]
          exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
        have hrp := (Real.hasDerivAt_rpow_const (p := q) (Or.inl (ne_of_gt (h1g θ hθ y hy)))).comp θ hlin
        exact hrp.const_mul (lam y)
      have hsum := HasDerivAt.fun_sum fun y hy => hterm y hy
      have hder : A' θ = ∑ y ∈ S j, lam y * (q * (1 + θ * g y) ^ (q - 1) * g y) := by
        dsimp [A']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hder]; exact hsum
    have hfd : ∀ θ, |θ| < δ → HasDerivAt f (f' θ) θ := fun θ hθ => by
      have h1 := (Real.hasDerivAt_rpow_const (p := (n : ℝ) - L j) (Or.inl (ne_of_gt (hApos θ hθ)))).comp θ (hAd θ hθ)
      have h2 := HasDerivAt.fun_sum fun i (_ : i ∈ G0) => by
        have hlin : HasDerivAt (fun t => 1 + t * R g i) (R g i) θ := by
          have hraw := (hasDerivAt_const θ (1 : ℝ)).add ((hasDerivAt_id θ).mul_const (R g i))
          have hder : R g i = 0 + 1 * R g i := by ring
          rw [hder]
          exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
        have hp := ((hasDerivAt_pow n (1 + θ * R g i)).comp θ hlin).const_mul (μ i)
        exact hp
      have hsub := h1.sub h2
      have hfun : f = ((fun t => t ^ ((n : ℝ) - L j)) ∘ A) - fun t => ∑ i ∈ G0, μ i * (1 + t * R g i) ^ n := by
        funext t; simp only [f, Pi.sub_apply, Function.comp_apply]
      have hder : f' θ = ((n : ℝ) - L j) * (A θ) ^ ((n : ℝ) - L j - 1) * A' θ -
          ∑ i ∈ G0, μ i * ((n : ℝ) * (1 + θ * R g i) ^ (n - 1) * R g i) := by
        dsimp [f']; rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfun, hder]; exact hsub
    have hAd2 : HasDerivAt A' (q * (q - 1) * ∑ y ∈ S j, lam y * (g y) ^ 2) 0 := by
      have hterm : ∀ y ∈ S j, HasDerivAt (fun t => lam y * g y * (1 + t * g y) ^ (q - 1))
          (lam y * g y * ((q - 1) * (1 + (0 : ℝ) * g y) ^ (q - 1 - 1) * g y)) 0 := fun y hy => by
        have hlin : HasDerivAt (fun t => 1 + t * g y) (g y) 0 := by
          have hraw := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).mul_const (g y))
          have hder : g y = 0 + 1 * g y := by ring
          rw [hder]
          exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
        have h10 : (1 : ℝ) + 0 * g y ≠ 0 := by norm_num
        exact ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl h10)).comp 0 hlin).const_mul (lam y * g y)
      have hsum := (HasDerivAt.fun_sum fun y hy => hterm y hy).const_mul q
      have hder : q * (q - 1) * ∑ y ∈ S j, lam y * (g y) ^ 2 =
          q * ∑ y ∈ S j, lam y * g y * ((q - 1) * (1 + (0 : ℝ) * g y) ^ (q - 1 - 1) * g y) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by simp; ring
      rw [hder]; exact hsum
    have hA'0 : A' 0 = q * ∑ y ∈ S j, lam y * g y := by dsimp [A']; simp
    have hfd2 : HasDerivAt f'
        ((n : ℝ) * ((n : ℝ) - q) * (∑ y ∈ S j, lam y * g y) ^ 2 +
         (n : ℝ) * (q - 1) * (∑ y ∈ S j, lam y * (g y) ^ 2) -
         (n : ℝ) * ((n : ℝ) - 1) * (∑ i ∈ G0, μ i * (R g i) ^ 2)) 0 := by
      have hA0_ne : A 0 ≠ 0 := by rw [hA0]; exact one_ne_zero
      have hAp : HasDerivAt (fun t => (A t) ^ ((n : ℝ) - L j - 1))
          (((n : ℝ) - L j - 1) * (A 0) ^ ((n : ℝ) - L j - 1 - 1) * A' 0) 0 :=
        (Real.hasDerivAt_rpow_const (p := (n : ℝ) - L j - 1) (Or.inl hA0_ne)).comp 0 (hAd 0 (by simpa using hδ))
      have hprod := (hAp.const_mul ((n : ℝ) - L j)).mul hAd2
      have hsum2 := (HasDerivAt.fun_sum fun i (_ : i ∈ G0) => by
        have hlin : HasDerivAt (fun t => 1 + t * R g i) (R g i) 0 := by
          have hraw := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).mul_const (R g i))
          have hder : R g i = 0 + 1 * R g i := by ring
          rw [hder]
          exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
        exact ((hasDerivAt_pow (n - 1) (1 + (0 : ℝ) * R g i)).comp 0 hlin).const_mul (μ i * R g i)).const_mul (n : ℝ)
      have hsub := hprod.sub hsum2
      have hfun : f' = (fun y => ((n : ℝ) - L j) * (A y) ^ ((n : ℝ) - L j - 1)) * A' -
          fun y => (n : ℝ) * ∑ i ∈ G0, μ i * R g i * (1 + y * R g i) ^ (n - 1) := by
        funext t; simp only [f', Pi.sub_apply, Pi.mul_apply]
      have hder : (n : ℝ) * ((n : ℝ) - q) * (∑ y ∈ S j, lam y * g y) ^ 2 +
          (n : ℝ) * (q - 1) * (∑ y ∈ S j, lam y * (g y) ^ 2) -
          (n : ℝ) * ((n : ℝ) - 1) * (∑ i ∈ G0, μ i * (R g i) ^ 2) =
          ((n : ℝ) - L j) * (((n : ℝ) - L j - 1) * (A 0) ^ ((n : ℝ) - L j - 1 - 1) * A' 0) * A' 0 +
          ((n : ℝ) - L j) * (A 0) ^ ((n : ℝ) - L j - 1) * (q * (q - 1) * ∑ y ∈ S j, lam y * (g y) ^ 2) -
          (n : ℝ) * ∑ i ∈ G0, μ i * R g i * (((n - 1 : ℕ) : ℝ) * (1 + (0 : ℝ) * R g i) ^ (n - 1 - 1) * R g i) := by
        rw [hA0, Real.one_rpow, Real.one_rpow, hA'0]
        have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        simp only [zero_mul, add_zero, one_pow, mul_one, hcast_n1]
        have hsum_eq : (n : ℝ) * ∑ i ∈ G0, μ i * R g i * (((n : ℝ) - 1) * R g i) =
            (n : ℝ) * ((n : ℝ) - 1) * ∑ i ∈ G0, μ i * (R g i) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_eq]
        have h1 : ((n : ℝ) - L j) * (((n : ℝ) - L j - 1) * (q * ∑ y ∈ S j, lam y * g y)) *
            (q * ∑ y ∈ S j, lam y * g y) = (n : ℝ) * ((n : ℝ) - q) * (∑ y ∈ S j, lam y * g y) ^ 2 := by
          linear_combination ((n : ℝ) - L j - 1) * (∑ y ∈ S j, lam y * g y) ^ 2 * q * hnq +
            (n : ℝ) * (∑ y ∈ S j, lam y * g y) ^ 2 * hnq
        have h2 : ((n : ℝ) - L j) * (q * (q - 1) * ∑ y ∈ S j, lam y * (g y) ^ 2) =
            (n : ℝ) * (q - 1) * ∑ y ∈ S j, lam y * (g y) ^ 2 := by
          linear_combination (q - 1) * (∑ y ∈ S j, lam y * (g y) ^ 2) * hnq
        linarith
      rw [hfun, hder]; exact hsub
    obtain ⟨hf'0, hf''0⟩ := deriv_and_snd_deriv_nonneg_of_local_min hδ hf0 hfge hfd hfd2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    dsimp [f'] at hf'0
    rw [hA0, Real.one_rpow, mul_one, hA'0] at hf'0
    simp only [zero_mul, add_zero, one_pow, mul_one] at hf'0
    have hfirst_mul : (n : ℝ) * (∑ y ∈ S j, lam y * g y) = (n : ℝ) * (∑ i ∈ G0, μ i * R g i) := by
      have : ((n : ℝ) - L j) * (q * ∑ y ∈ S j, lam y * g y) = (n : ℝ) * ∑ y ∈ S j, lam y * g y := by
        linear_combination (∑ y ∈ S j, lam y * g y) * hnq
      linarith
    have hfirst : ∑ i ∈ G0, μ i * R g i = ∑ y ∈ S j, lam y * g y := by
      nlinarith [hn_pos]
    have hsecond : ∑ i ∈ G0, μ i * (R g i) ^ 2 ≤
        ((q - 1) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * (g y) ^ 2) +
        (((n : ℝ) - q) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * g y) ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right (show (n : ℝ) * ((n : ℝ) - 1) * ∑ i ∈ G0, μ i * (R g i) ^ 2 ≤
          (n : ℝ) * ((n : ℝ) - q) * (∑ y ∈ S j, lam y * g y) ^ 2 +
          (n : ℝ) * (q - 1) * (∑ y ∈ S j, lam y * (g y) ^ 2) by linarith) (le_of_lt (mul_pos hn_pos hn1_pos))
      have h1 : (n : ℝ) * ((n : ℝ) - 1) * (∑ i ∈ G0, μ i * (R g i) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) =
          ∑ i ∈ G0, μ i * (R g i) ^ 2 := by field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
      have h2 : ((n : ℝ) * ((n : ℝ) - q) * (∑ y ∈ S j, lam y * g y) ^ 2 +
          (n : ℝ) * (q - 1) * (∑ y ∈ S j, lam y * (g y) ^ 2)) / ((n : ℝ) * ((n : ℝ) - 1)) =
          ((q - 1) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * (g y) ^ 2) +
          (((n : ℝ) - q) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * g y) ^ 2 := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]; ring
      linarith
    exact ⟨hfirst, hsecond⟩
  refine ⟨hvar, ?_⟩
  intro T hTsub hTne
  let gT : Fin N → ℝ := fun y => if y ∈ T then 1 else 0
  have hlamT_pos : 0 < ∑ y ∈ T, lam y := Finset.sum_pos (fun y hy => hlam_pos y (hTsub hy)) hTne
  have hfirstT := (hvar gT).1
  have hlamT_eq : ∑ y ∈ S j, lam y * gT y = ∑ y ∈ T, lam y := by
    dsimp [gT]
    have hrew : ∀ y ∈ S j, lam y * (if y ∈ T then (1 : ℝ) else 0) = if y ∈ T then lam y else 0 := fun y _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
    have hfilt : (S j).filter (fun y => y ∈ T) = T := by
      ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hy => ⟨hTsub hy, hy⟩⟩
    rw [hfilt]
  rw [hlamT_eq] at hfirstT
  have hconv_n : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (n : ℝ)) :=
    convexOn_rpow (by exact_mod_cast (by omega : 1 ≤ n))
  have hjensen := hconv_n.map_sum_le (t := G0) (w := μ) (p := fun i => max 0 (R gT i))
    hμ_nn hμ_sum (fun _ _ => le_max_left _ _)
  simp only [smul_eq_mul, Real.rpow_natCast] at hjensen
  have hR_le_pos : ∑ y ∈ T, lam y ≤ ∑ i ∈ G0, μ i * max 0 (R gT i) := by
    rw [← hfirstT]; exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_max_right 0 _) (hμ_nn i hi)
  have hpow_le : (∑ y ∈ T, lam y) ^ n ≤ ∑ i ∈ G0, μ i * (max 0 (R gT i)) ^ n :=
    le_trans (pow_le_pow_left₀ (le_of_lt hlamT_pos) hR_le_pos n) hjensen
  have hrest_bd := hsingle T hTsub hTne (ν j) (fun y hy => hνpos j hj y (hTsub hy))
  have hRT_eq : ∀ i ∈ G0, max 0 (R gT i) =
      max 0 (∑ y ∈ T, ν j y * (adjInd c j i y - p j - β j)) / (colMean c j (S j) (ν j) i - p j - β j) := by
    intro i hi
    have hzi : 0 < colMean c j (S j) (ν j) i - p j - β j := (Finset.mem_filter.mp hi).2 j hj
    dsimp [R, gT]
    have hsumT : ∑ y ∈ S j, ν j y * (if y ∈ T then (1 : ℝ) else 0) * (adjInd c j i y - p j - β j) =
        ∑ y ∈ T, ν j y * (adjInd c j i y - p j - β j) := by
      have h1 : ∀ y ∈ S j, ν j y * (if y ∈ T then (1 : ℝ) else 0) * (adjInd c j i y - p j - β j) =
          if y ∈ T then ν j y * (adjInd c j i y - p j - β j) else 0 := fun y _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hfilt : (S j).filter (fun y => y ∈ T) = T := by
        ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hy => ⟨hTsub hy, hy⟩⟩
      rw [hfilt]
    have hmax_div : max 0 ((∑ y ∈ T, ν j y * (adjInd c j i y - p j - β j)) / (colMean c j (S j) (ν j) i - p j - β j)) =
        max 0 (∑ y ∈ T, ν j y * (adjInd c j i y - p j - β j)) / (colMean c j (S j) (ν j) i - p j - β j) := by
      rcases le_total 0 (∑ y ∈ T, ν j y * (adjInd c j i y - p j - β j)) with h | h
      · rw [max_eq_right h, max_eq_right (div_nonneg h (le_of_lt hzi))]
      · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h (le_of_lt hzi)), zero_div]
    rw [hsumT, hmax_div]
  have hsum_eq : ∑ i ∈ G0, μ i * (max 0 (R gT i)) ^ n =
      ∑ i ∈ G0, μ i * (max 0 (∑ y ∈ T, ν j y * (adjInd c j i y - p j - β j)) /
        (colMean c j (S j) (ν j) i - p j - β j)) ^ n :=
    Finset.sum_congr rfl fun i hi => by rw [hRT_eq i hi]
  have hratio_eq : (∑ y ∈ T, (ν j y) ^ q) / (∑ y ∈ S j, (ν j y) ^ q) = ∑ y ∈ T, lam y := by
    dsimp [lam]; rw [Finset.sum_div]
  rw [hsum_eq] at hpow_le
  rw [hratio_eq] at hrest_bd
  have hcomb : (∑ y ∈ T, lam y) ^ (n : ℝ) ≤ (∑ y ∈ T, lam y) ^ ((n : ℝ) - L j) * ((T.card : ℝ) / ((S j).card : ℝ)) ^ η := by
    rw [Real.rpow_natCast]; exact le_trans hpow_le hrest_bd
  have hdiv_pow : (∑ y ∈ T, lam y) ^ (L j) ≤ ((T.card : ℝ) / ((S j).card : ℝ)) ^ η := by
    have hsplit : (∑ y ∈ T, lam y) ^ (n : ℝ) = (∑ y ∈ T, lam y) ^ ((n : ℝ) - L j) * (∑ y ∈ T, lam y) ^ (L j) := by
      rw [← Real.rpow_add hlamT_pos]; congr 1; ring
    rw [hsplit] at hcomb
    exact le_of_mul_le_mul_left hcomb (Real.rpow_pos_of_pos hlamT_pos _)
  have hinvL : 0 < (L j)⁻¹ := inv_pos.mpr (hL j hj).1
  have hfin := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hlamT_pos _)) hdiv_pow (le_of_lt hinvL)
  rw [← Real.rpow_mul (le_of_lt hlamT_pos), mul_inv_cancel₀ (ne_of_gt (hL j hj).1), Real.rpow_one,
    ← Real.rpow_mul (by positivity)] at hfin
  simpa [div_eq_mul_inv] using hfin

private lemma col_lambda_nu_close
    {X0 W : Finset (Fin N)}
    {X : Finset (Fin N)} {Y : Fin 3 → Finset (Fin N)} {h : Fin 3 → ℕ}
    {S : Fin 3 → Finset (Fin N)} {ν : Fin 3 → Fin N → ℝ} {β : Fin 3 → ℝ}
    (hL : ∀ j ∈ I, 0 < L j ∧ L j < (n : ℝ)) (hη : 0 < η) (hn3 : 3 ≤ n)
    (hw : MultiWalk c I X0 (fun _ => W) h X Y)
    (hS : ∀ j ∈ I, S j ⊆ Y j ∧ (S j).Nonempty)
    (hdom : (ν, β) ∈ multiDom I S) (hV_pos : 0 < multiV c I p n X S ν β)
    (hβpos : ∀ j ∈ I, 0 < β j) (hνpos : ∀ j ∈ I, ∀ y ∈ S j, 0 < ν j y)
    (hglob : ∀ (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)) (h' : Fin 3 → ℕ)
      (S' : Fin 3 → Finset (Fin N)) (ν' : Fin 3 → Fin N → ℝ) (β' : Fin 3 → ℝ),
      MultiWalk c I X0 (fun _ => W) h' X' Y' →
      (∀ j ∈ I, S' j ⊆ Y' j ∧ (S' j).Nonempty) →
      (ν', β') ∈ multiDom I S' →
      multiObj c I p L u η n X' h' S' ν' β' ≤ multiObj c I p L u η n X h S ν β)
    {j : Fin 3} (hj : j ∈ I) (hp0j : 0 < p j) (hηL : η < L j)
    (hn_big : max (8 * (L j) ^ 2 / η) (2 * L j) ≤ (n : ℝ)) :
    let r : ℝ := η / L j
    let c0 : ℝ := r / 2
    let Cexp : ℝ := Real.exp c0 * (1 / (1 - Real.exp (c0 - r)) + 1 / (1 - Real.exp (c0 - 1)))
    let M1 : ℝ := (4 * L j / c0) * Cexp
    let M2 : ℝ := (32 * (L j) ^ 2 / c0 ^ 2) * Cexp
    let M3 : ℝ := M1 ^ 2 + M2 + M1 * M2 + M2 ^ 2 / 4
    let V := multiV c I p n X S ν β
    let G0 := X.filter fun i => ∀ m ∈ I, 0 < colMean c m (S m) (ν m) i - p m - β m
    let μ : Fin N → ℝ := fun i => (∏ m ∈ I, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n) / V
    let q : ℝ := (n : ℝ) / ((n : ℝ) - L j)
    let lam : Fin N → ℝ := fun y => (ν j y) ^ q / ∑ z ∈ S j, (ν j z) ^ q
    2 * M1 ≤ (n : ℝ) →
      (∑ y ∈ S j, |lam y - ν j y|) ≤ Real.sqrt (8 * M2 + 8 * M1 ^ 2) / (n : ℝ) ∧
      (∑ i ∈ G0, μ i * ((n : ℝ) * ((∑ y ∈ S j, lam y * adjInd c j i y) - colMean c j (S j) (ν j) i)) ^ 2) ≤
        (4 * L j * (8 * M2 + 2 * M1 ^ 2) + M3 ^ 2) / (n : ℝ) ^ 2 := by
  intro r c0 Cexp M1 M2 M3 V G0 μ q lam hnM1
  have hLj0 : 0 < L j := (hL j hj).1
  have hr0 : 0 < r := div_pos hη hLj0
  have hr1 : r < 1 := (div_lt_one hLj0).mpr hηL
  have hc0pos : 0 < c0 := by dsimp [c0]; linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnL : 0 < (n : ℝ) - L j := sub_pos.mpr (hL j hj).2
  have hqpos : 0 < q := div_pos hnpos hnL
  have hlam_den : 0 < ∑ z ∈ S j, (ν j z) ^ q :=
    lq_sum_pos (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 hqpos
  have hlam_sum : ∑ y ∈ S j, lam y = 1 := by dsimp [lam]; rw [← Finset.sum_div, div_self (ne_of_gt hlam_den)]
  have hlam_pos : ∀ y ∈ S j, 0 < lam y := fun y hy => div_pos (Real.rpow_pos_of_pos (hνpos j hj y hy) q) hlam_den
  have hspos : (0 : ℝ) < (S j).card := by exact_mod_cast (hS j hj).2.card_pos
  obtain ⟨hvar, hsupp⟩ := single_col_var_and_supp c I p L u η n hL hη hn3 hw hS hdom hV_pos hβpos hνpos hglob hj
  have hexp_mom := exp_moment_of_supp_card (hS j hj).2 hlam_pos hlam_sum hr0 hr1 hsupp
  let Z : Fin N → ℝ := fun y => Real.log (((S j).card : ℝ) * lam y)
  let U : Fin N → ℝ := fun y => L j * Z y / (n : ℝ)
  let sm : ℝ := ∑ y ∈ S j, lam y * Real.exp (-U y)
  let sp : ℝ := ∑ y ∈ S j, lam y * Real.exp (U y)
  have hsm_pos : 0 < sm := Finset.sum_pos (fun y hy => mul_pos (hlam_pos y hy) (Real.exp_pos _)) (hS j hj).2
  have hrat : ∀ y ∈ S j, ν j y / lam y = Real.exp (-U y) / sm := by
    set Dq : ℝ := ∑ z ∈ S j, (ν j z) ^ q
    let K : ℝ := Dq ^ (1 / q) * ((S j).card : ℝ) ^ (L j / (n : ℝ))
    have hK_eq : ∀ y ∈ S j, ν j y = K * (lam y * Real.exp (-U y)) := fun y hy => by
      have h1 : ν j y = (Dq * lam y) ^ (1 / q) := by
        dsimp [lam, Dq]; rw [mul_div_cancel₀ _ (ne_of_gt hlam_den), ← Real.rpow_mul (le_of_lt (hνpos j hj y hy)),
          mul_one_div_cancel (ne_of_gt hqpos), Real.rpow_one]
      have h1q : 1 / q = 1 - L j / (n : ℝ) := by dsimp [q]; field_simp [ne_of_gt hnpos, ne_of_gt hnL]
      have h2 : (lam y) ^ (1 / q) = lam y * ((S j).card : ℝ) ^ (L j / (n : ℝ)) * Real.exp (-U y) := by
        rw [h1q, Real.rpow_sub (hlam_pos y hy), Real.rpow_one]
        have h3 : Real.exp (-U y) = (((S j).card : ℝ) * lam y) ^ (-(L j / (n : ℝ))) := by
          dsimp [U, Z]
          rw [show -(L j * Real.log (((S j).card : ℝ) * lam y) / (n : ℝ)) =
            Real.log (((S j).card : ℝ) * lam y) * (-(L j / (n : ℝ))) by ring,
            ← Real.rpow_def_of_pos (mul_pos hspos (hlam_pos y hy))]
        rw [h3, Real.mul_rpow (le_of_lt hspos) (le_of_lt (hlam_pos y hy)),
          Real.rpow_neg (le_of_lt hspos), Real.rpow_neg (le_of_lt (hlam_pos y hy))]
        have hsp_ne : ((S j).card : ℝ) ^ (L j / (n : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hspos _)
        field_simp [hsp_ne]
      rw [h1, Real.mul_rpow (le_of_lt hlam_den) (le_of_lt (hlam_pos y hy)), h2]; dsimp [K]; ring
    have hKsm : K * sm = 1 := by
      calc K * sm = ∑ y ∈ S j, K * (lam y * Real.exp (-U y)) := by dsimp [sm]; rw [Finset.mul_sum]
        _ = ∑ y ∈ S j, ν j y := Finset.sum_congr rfl fun y hy => (hK_eq y hy).symm
        _ = 1 := (hdom.2.1 j hj).1
    intro y hy
    rw [hK_eq y hy, show K * (lam y * Real.exp (-U y)) / lam y = K * Real.exp (-U y) by
      field_simp [ne_of_gt (hlam_pos y hy)]]
    have hK_eq_inv : K = 1 / sm := eq_div_of_mul_eq (ne_of_gt hsm_pos) hKsm
    rw [hK_eq_inv]; ring
  have hLn_le : L j / (n : ℝ) ≤ c0 / 4 := by
    have h1 : 8 * (L j) ^ 2 / η ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_big
    rw [div_le_iff₀ hnpos]; dsimp [c0, r]
    have h2 : 8 * (L j) ^ 2 ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp h1
    have h3 := div_le_div_of_nonneg_right h2 (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 8) hLj0))
    have hlhs : 8 * (L j) ^ 2 / (8 * L j) = L j := by field_simp [ne_of_gt hLj0]
    have hrhs : (n : ℝ) * η / (8 * L j) = η / L j / 2 / 4 * (n : ℝ) := by field_simp [ne_of_gt hLj0]; ring
    linarith only [h3, hlhs, hrhs]
  have hU_abs : ∀ y, |U y| ≤ (c0 / 4) * |Z y| := fun y => by
    dsimp [U]; rw [abs_div, abs_mul, abs_of_pos hLj0, abs_of_pos hnpos, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hLn_le (abs_nonneg _)
  have hM1_sum : ∑ y ∈ S j, lam y * (|U y| * Real.exp |U y|) ≤ M1 / (n : ℝ) := by
    have hpt : ∀ y ∈ S j, |U y| * Real.exp |U y| ≤ (4 * L j / (c0 * (n : ℝ))) * Real.exp (c0 * |Z y|) := fun y _ => by
      have h1 : (c0 / 4) * |Z y| ≤ Real.exp ((c0 / 4) * |Z y|) := by linarith only [Real.add_one_le_exp ((c0 / 4) * |Z y|)]
      have hZ_le : |Z y| ≤ (4 / c0) * Real.exp ((c0 / 4) * |Z y|) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 / c0 by positivity)
        have h4 : (4 / c0) * ((c0 / 4) * |Z y|) = |Z y| := by field_simp [ne_of_gt hc0pos]
        linarith only [hmul, h4]
      have hU_eq : |U y| = (L j / (n : ℝ)) * |Z y| := by
        dsimp [U]; rw [abs_div, abs_mul, abs_of_pos hLj0, abs_of_pos hnpos]; ring
      have hexp1 : Real.exp |U y| ≤ Real.exp ((c0 / 4) * |Z y|) := Real.exp_le_exp.mpr (hU_abs y)
      have hexp2 : Real.exp ((c0 / 4) * |Z y|) * Real.exp ((c0 / 4) * |Z y|) ≤ Real.exp (c0 * |Z y|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hc0pos, abs_nonneg (Z y)])
      calc |U y| * Real.exp |U y|
          = (L j / (n : ℝ)) * |Z y| * Real.exp |U y| := congrArg (· * Real.exp |U y|) hU_eq
        _ ≤ (L j / (n : ℝ)) * ((4 / c0) * Real.exp ((c0 / 4) * |Z y|)) * Real.exp ((c0 / 4) * |Z y|) := by
            have hA : (L j / (n : ℝ)) * |Z y| ≤ (L j / (n : ℝ)) * ((4 / c0) * Real.exp ((c0 / 4) * |Z y|)) :=
              mul_le_mul_of_nonneg_left hZ_le (by positivity)
            exact mul_le_mul hA hexp1 (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = (4 * L j / (c0 * (n : ℝ))) * (Real.exp ((c0 / 4) * |Z y|) * Real.exp ((c0 / 4) * |Z y|)) := by ring
        _ ≤ (4 * L j / (c0 * (n : ℝ))) * Real.exp (c0 * |Z y|) :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
    calc ∑ y ∈ S j, lam y * (|U y| * Real.exp |U y|)
        ≤ ∑ y ∈ S j, lam y * ((4 * L j / (c0 * (n : ℝ))) * Real.exp (c0 * |Z y|)) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hpt y hy) (le_of_lt (hlam_pos y hy))
      _ = (4 * L j / (c0 * (n : ℝ))) * ∑ y ∈ S j, lam y * Real.exp (c0 * |Z y|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (4 * L j / (c0 * (n : ℝ))) * Cexp := mul_le_mul_of_nonneg_left hexp_mom (by positivity)
      _ = M1 / (n : ℝ) := by dsimp [M1]; ring
  have hM2_sum : ∑ y ∈ S j, lam y * ((U y) ^ 2 * Real.exp (2 * |U y|)) ≤ M2 / (n : ℝ) ^ 2 := by
    have hpt : ∀ y ∈ S j, (U y) ^ 2 * Real.exp (2 * |U y|) ≤
        (32 * (L j) ^ 2 / (c0 ^ 2 * (n : ℝ) ^ 2)) * Real.exp (c0 * |Z y|) := fun y _ => by
      have hsq_exp : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ 2 * Real.exp t := fun t ht => by
        have h1 := t5_le_exp t
        have hrest : 0 ≤ 1 + t + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 := by positivity
        linarith only [h1, hrest]
      have hZ2 : ((c0 / 4) * |Z y|) ^ 2 ≤ 2 * Real.exp ((c0 / 4) * |Z y|) := hsq_exp _ (by positivity)
      have hZsq : (Z y) ^ 2 ≤ (32 / c0 ^ 2) * Real.exp ((c0 / 4) * |Z y|) := by
        have h1 : (Z y) ^ 2 = (16 / c0 ^ 2) * ((c0 / 4) * |Z y|) ^ 2 := by
          rw [mul_pow, sq_abs]; field_simp [ne_of_gt hc0pos]; ring
        have h16nn : (0 : ℝ) ≤ 16 / c0 ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_left hZ2 h16nn
        have h32 : (16 / c0 ^ 2) * (2 * Real.exp ((c0 / 4) * |Z y|)) = (32 / c0 ^ 2) * Real.exp ((c0 / 4) * |Z y|) := by ring
        linarith only [h1, hm, h32]
      have hexp1 : Real.exp (2 * |U y|) ≤ Real.exp ((c0 / 2) * |Z y|) :=
        Real.exp_le_exp.mpr (by linarith only [hU_abs y])
      have hexp2 : Real.exp ((c0 / 4) * |Z y|) * Real.exp ((c0 / 2) * |Z y|) ≤ Real.exp (c0 * |Z y|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hc0pos, abs_nonneg (Z y)])
      have hU2 : (U y) ^ 2 = ((L j) ^ 2 / (n : ℝ) ^ 2) * (Z y) ^ 2 := by dsimp [U]; ring
      calc (U y) ^ 2 * Real.exp (2 * |U y|)
          = ((L j) ^ 2 / (n : ℝ) ^ 2) * (Z y) ^ 2 * Real.exp (2 * |U y|) := congrArg (· * Real.exp (2 * |U y|)) hU2
        _ ≤ ((L j) ^ 2 / (n : ℝ) ^ 2) * ((32 / c0 ^ 2) * Real.exp ((c0 / 4) * |Z y|)) * Real.exp ((c0 / 2) * |Z y|) := by
            have hA := mul_le_mul_of_nonneg_left hZsq (show (0 : ℝ) ≤ (L j) ^ 2 / (n : ℝ) ^ 2 by positivity)
            exact mul_le_mul hA hexp1 (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = (32 * (L j) ^ 2 / (c0 ^ 2 * (n : ℝ) ^ 2)) * (Real.exp ((c0 / 4) * |Z y|) * Real.exp ((c0 / 2) * |Z y|)) := by ring
        _ ≤ (32 * (L j) ^ 2 / (c0 ^ 2 * (n : ℝ) ^ 2)) * Real.exp (c0 * |Z y|) :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
    calc ∑ y ∈ S j, lam y * ((U y) ^ 2 * Real.exp (2 * |U y|))
        ≤ ∑ y ∈ S j, lam y * ((32 * (L j) ^ 2 / (c0 ^ 2 * (n : ℝ) ^ 2)) * Real.exp (c0 * |Z y|)) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hpt y hy) (le_of_lt (hlam_pos y hy))
      _ = (32 * (L j) ^ 2 / (c0 ^ 2 * (n : ℝ) ^ 2)) * ∑ y ∈ S j, lam y * Real.exp (c0 * |Z y|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (32 * (L j) ^ 2 / (c0 ^ 2 * (n : ℝ) ^ 2)) * Cexp := mul_le_mul_of_nonneg_left hexp_mom (by positivity)
      _ = M2 / (n : ℝ) ^ 2 := by dsimp [M2]; ring
  have hsm_err : |sm - 1| ≤ M1 / (n : ℝ) := by
    have hrew : sm - 1 = ∑ y ∈ S j, lam y * (Real.exp (-U y) - 1) := by
      have h1 : sm - 1 = (∑ y ∈ S j, lam y * Real.exp (-U y)) - ∑ y ∈ S j, lam y := by
        dsimp [sm]; rw [hlam_sum]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hrew]
    calc |∑ y ∈ S j, lam y * (Real.exp (-U y) - 1)|
        ≤ ∑ y ∈ S j, |lam y * (Real.exp (-U y) - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S j, lam y * (|U y| * Real.exp |U y|) := Finset.sum_le_sum fun y hy => by
          rw [abs_mul, abs_of_pos (hlam_pos y hy)]
          have h := abs_exp_sub_one_le (-U y); rw [abs_neg] at h
          exact mul_le_mul_of_nonneg_left h (le_of_lt (hlam_pos y hy))
      _ ≤ M1 / (n : ℝ) := hM1_sum
  have hsm_lo : 1 / 2 ≤ sm := by
    have h1 : M1 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith only [hnM1]
    linarith only [(abs_le.mp hsm_err).1, h1]
  have hsm_hi : sm ≤ 2 := by
    have h1 : M1 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith only [hnM1]
    linarith only [(abs_le.mp hsm_err).2, h1]
  have hexpm_l2 : ∑ y ∈ S j, lam y * (Real.exp (-U y) - 1) ^ 2 ≤ M2 / (n : ℝ) ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun y hy => ?_) hM2_sum
    have h1 := abs_exp_sub_one_le (-U y); rw [abs_neg] at h1
    have h2 : (Real.exp (-U y) - 1) ^ 2 ≤ (U y) ^ 2 * Real.exp (2 * |U y|) := by
      rw [← sq_abs (Real.exp (-U y) - 1)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul] at hsq
      simpa using hsq
    exact mul_le_mul_of_nonneg_left h2 (le_of_lt (hlam_pos y hy))
  have hexpp_l2 : ∑ y ∈ S j, lam y * (Real.exp (U y) - 1) ^ 2 ≤ M2 / (n : ℝ) ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun y hy => ?_) hM2_sum
    have h1 := abs_exp_sub_one_le (U y)
    have h2 : (Real.exp (U y) - 1) ^ 2 ≤ (U y) ^ 2 * Real.exp (2 * |U y|) := by
      rw [← sq_abs (Real.exp (U y) - 1)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul] at hsq
      simpa using hsq
    exact mul_le_mul_of_nonneg_left h2 (le_of_lt (hlam_pos y hy))
  have htv : ∑ y ∈ S j, |lam y - ν j y| ≤ Real.sqrt (8 * M2 + 8 * M1 ^ 2) / (n : ℝ) := by
    have hsq_bd : ∑ y ∈ S j, lam y * (ν j y / lam y - 1) ^ 2 ≤ (8 * M2 + 8 * M1 ^ 2) / (n : ℝ) ^ 2 := by
      have hpt : ∀ y ∈ S j, (ν j y / lam y - 1) ^ 2 ≤ 8 * (Real.exp (-U y) - 1) ^ 2 + 8 * (sm - 1) ^ 2 := fun y hy => by
        rw [hrat y hy]
        have hdiff : Real.exp (-U y) / sm - 1 = ((Real.exp (-U y) - 1) - (sm - 1)) / sm := by
          field_simp [ne_of_gt hsm_pos]; ring
        rw [hdiff, div_pow]
        have hnum : ((Real.exp (-U y) - 1) - (sm - 1)) ^ 2 ≤ 2 * (Real.exp (-U y) - 1) ^ 2 + 2 * (sm - 1) ^ 2 := by
          nlinarith only [sq_nonneg ((Real.exp (-U y) - 1) + (sm - 1))]
        have hsm2 : (1 / 4 : ℝ) ≤ sm ^ 2 := by nlinarith only [hsm_lo]
        rw [div_le_iff₀ (sq_pos_of_pos hsm_pos)]
        nlinarith only [hnum, hsm2, sq_nonneg (Real.exp (-U y) - 1), sq_nonneg (sm - 1)]
      calc ∑ y ∈ S j, lam y * (ν j y / lam y - 1) ^ 2
          ≤ ∑ y ∈ S j, lam y * (8 * (Real.exp (-U y) - 1) ^ 2 + 8 * (sm - 1) ^ 2) :=
            Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hpt y hy) (le_of_lt (hlam_pos y hy))
        _ = 8 * (∑ y ∈ S j, lam y * (Real.exp (-U y) - 1) ^ 2) + 8 * (sm - 1) ^ 2 * (∑ y ∈ S j, lam y) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ 8 * (M2 / (n : ℝ) ^ 2) + 8 * (M1 / (n : ℝ)) ^ 2 * 1 := by
            rw [hlam_sum, mul_one]
            have hsm_sq : (sm - 1) ^ 2 ≤ (M1 / (n : ℝ)) ^ 2 := by
              rw [← sq_abs (sm - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hsm_err 2
            linarith only [hexpm_l2, hsm_sq]
        _ = (8 * M2 + 8 * M1 ^ 2) / (n : ℝ) ^ 2 := by ring
    have hcs : (∑ y ∈ S j, |lam y - ν j y|) ^ 2 ≤ ∑ y ∈ S j, lam y * (ν j y / lam y - 1) ^ 2 := by
      have hrew : ∑ y ∈ S j, |lam y - ν j y| = ∑ y ∈ S j, lam y * |ν j y / lam y - 1| := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have h1 : lam y - ν j y = -(lam y * (ν j y / lam y - 1)) := by field_simp [ne_of_gt (hlam_pos y hy)]; ring
        rw [h1, abs_neg, abs_mul, abs_of_pos (hlam_pos y hy)]
      rw [hrew]
      have hjens := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ ((2 : ℕ) : ℝ))).map_sum_le
        (t := S j) (w := lam) (p := fun y => |ν j y / lam y - 1|)
        (fun y hy => le_of_lt (hlam_pos y hy)) hlam_sum (fun _ _ => abs_nonneg _)
      simpa [smul_eq_mul, Real.rpow_natCast, sq_abs] using hjens
    have htot := le_trans hcs hsq_bd
    have hsqrt := Real.sqrt_le_sqrt htot
    have hCexp_nn : 0 ≤ Cexp := by
      have h1 : 0 < 1 - Real.exp (c0 - r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0]; linarith only [hr0]))
      have h2 : 0 < 1 - Real.exp (c0 - 1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0]; linarith only [hr0, hr1]))
      dsimp [Cexp]; positivity
    have hM2_nn : 0 ≤ M2 := by dsimp [M2]; positivity
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hnpos)] at hsqrt
    exact hsqrt
  refine ⟨htv, ?_⟩
  let g : Fin N → ℝ := fun y => (n : ℝ) * (lam y / ν j y - 1)
  have hg_l2 : ∑ y ∈ S j, lam y * (g y) ^ 2 ≤ 8 * M2 + 2 * M1 ^ 2 := by
    have hpt : ∀ y ∈ S j, (lam y / ν j y - 1) ^ 2 ≤ 8 * (Real.exp (U y) - 1) ^ 2 + 2 * (sm - 1) ^ 2 := fun y hy => by
      have hinv : lam y / ν j y = sm * Real.exp (U y) := by
        have h1 := hrat y hy
        have h2 : lam y / ν j y = (ν j y / lam y)⁻¹ := (inv_div _ _).symm
        rw [h2, h1, inv_div, Real.exp_neg, div_inv_eq_mul]
      rw [hinv, show sm * Real.exp (U y) - 1 = sm * (Real.exp (U y) - 1) + (sm - 1) by ring]
      have h1 : (sm * (Real.exp (U y) - 1) + (sm - 1)) ^ 2 ≤
          2 * (sm * (Real.exp (U y) - 1)) ^ 2 + 2 * (sm - 1) ^ 2 := by
        nlinarith only [sq_nonneg (sm * (Real.exp (U y) - 1) - (sm - 1))]
      have hsm2 : sm ^ 2 ≤ 4 := by nlinarith only [hsm_lo, hsm_hi]
      have hmul2 : (sm * (Real.exp (U y) - 1)) ^ 2 = sm ^ 2 * (Real.exp (U y) - 1) ^ 2 := mul_pow _ _ 2
      have h2 := mul_le_mul_of_nonneg_right hsm2 (sq_nonneg (Real.exp (U y) - 1))
      linarith only [h1, hmul2, h2]
    calc ∑ y ∈ S j, lam y * (g y) ^ 2
        = (n : ℝ) ^ 2 * ∑ y ∈ S j, lam y * (lam y / ν j y - 1) ^ 2 := by
          dsimp [g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (n : ℝ) ^ 2 * ∑ y ∈ S j, lam y * (8 * (Real.exp (U y) - 1) ^ 2 + 2 * (sm - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hpt y hy) (le_of_lt (hlam_pos y hy))) (by positivity)
      _ = (n : ℝ) ^ 2 * (8 * (∑ y ∈ S j, lam y * (Real.exp (U y) - 1) ^ 2) + 2 * (sm - 1) ^ 2 * ∑ y ∈ S j, lam y) := by
          congr 1; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (n : ℝ) ^ 2 * (8 * (M2 / (n : ℝ) ^ 2) + 2 * (M1 / (n : ℝ)) ^ 2 * 1) := by
          rw [hlam_sum, mul_one]
          have hsm_sq : (sm - 1) ^ 2 ≤ (M1 / (n : ℝ)) ^ 2 := by
            rw [← sq_abs (sm - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hsm_err 2
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * M2 + 2 * M1 ^ 2 := by field_simp [ne_of_gt hnpos]
  have hg_mean : |∑ y ∈ S j, lam y * g y| ≤ M3 / (n : ℝ) := by
    let ubar : ℝ := ∑ y ∈ S j, lam y * U y
    let rp : ℝ := sp - 1 - ubar
    let rm : ℝ := sm - 1 + ubar
    have hubar : |ubar| ≤ M1 / (n : ℝ) := by
      calc |ubar| ≤ ∑ y ∈ S j, |lam y * U y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ S j, lam y * (|U y| * Real.exp |U y|) := Finset.sum_le_sum fun y hy => by
            rw [abs_mul, abs_of_pos (hlam_pos y hy)]
            have h1 : 1 ≤ Real.exp |U y| := Real.one_le_exp (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg _) h1) (le_of_lt (hlam_pos y hy))
        _ ≤ M1 / (n : ℝ) := hM1_sum
    have hrp : |rp| ≤ M2 / (2 * (n : ℝ) ^ 2) := by
      have hrew : rp = ∑ y ∈ S j, lam y * (Real.exp (U y) - 1 - U y) := by
        calc rp = (∑ y ∈ S j, lam y * Real.exp (U y)) - (∑ y ∈ S j, lam y) - (∑ y ∈ S j, lam y * U y) := by
              dsimp [rp, sp, ubar]; rw [hlam_sum]
          _ = ∑ y ∈ S j, (lam y * Real.exp (U y) - lam y - lam y * U y) := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          _ = ∑ y ∈ S j, lam y * (Real.exp (U y) - 1 - U y) := Finset.sum_congr rfl fun y _ => by ring
      rw [hrew]
      calc |∑ y ∈ S j, lam y * (Real.exp (U y) - 1 - U y)|
          ≤ ∑ y ∈ S j, |lam y * (Real.exp (U y) - 1 - U y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (1 / 2 : ℝ) * ∑ y ∈ S j, lam y * ((U y) ^ 2 * Real.exp (2 * |U y|)) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy => ?_
            rw [abs_mul, abs_of_pos (hlam_pos y hy)]
            have h1 := abs_exp_sub_one_sub_le (U y)
            have h2 : Real.exp |U y| ≤ Real.exp (2 * |U y|) := Real.exp_le_exp.mpr (by linarith only [abs_nonneg (U y)])
            have h3 : (1 / 2 : ℝ) * (U y) ^ 2 * Real.exp |U y| ≤ (1 / 2 : ℝ) * ((U y) ^ 2 * Real.exp (2 * |U y|)) := by
              have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (U y)))
              linarith only [hm]
            have h4 := mul_le_mul_of_nonneg_left (le_trans h1 h3) (le_of_lt (hlam_pos y hy))
            linarith only [h4]
        _ ≤ (1 / 2 : ℝ) * (M2 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hM2_sum (by norm_num)
        _ = M2 / (2 * (n : ℝ) ^ 2) := by ring
    have hrm : |rm| ≤ M2 / (2 * (n : ℝ) ^ 2) := by
      have hrew : rm = ∑ y ∈ S j, lam y * (Real.exp (-U y) - 1 - (-U y)) := by
        calc rm = (∑ y ∈ S j, lam y * Real.exp (-U y)) - (∑ y ∈ S j, lam y) + (∑ y ∈ S j, lam y * U y) := by
              dsimp [rm, sm, ubar]; rw [hlam_sum]
          _ = ∑ y ∈ S j, (lam y * Real.exp (-U y) - lam y + lam y * U y) := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          _ = ∑ y ∈ S j, lam y * (Real.exp (-U y) - 1 - (-U y)) := Finset.sum_congr rfl fun y _ => by ring
      rw [hrew]
      calc |∑ y ∈ S j, lam y * (Real.exp (-U y) - 1 - (-U y))|
          ≤ ∑ y ∈ S j, |lam y * (Real.exp (-U y) - 1 - (-U y))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (1 / 2 : ℝ) * ∑ y ∈ S j, lam y * ((U y) ^ 2 * Real.exp (2 * |U y|)) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy => ?_
            rw [abs_mul, abs_of_pos (hlam_pos y hy)]
            have h1 := abs_exp_sub_one_sub_le (-U y); rw [neg_sq, abs_neg] at h1
            have h2 : Real.exp |U y| ≤ Real.exp (2 * |U y|) := Real.exp_le_exp.mpr (by linarith only [abs_nonneg (U y)])
            have h3 : (1 / 2 : ℝ) * (U y) ^ 2 * Real.exp |U y| ≤ (1 / 2 : ℝ) * ((U y) ^ 2 * Real.exp (2 * |U y|)) := by
              have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (U y)))
              linarith only [hm]
            have h4 := mul_le_mul_of_nonneg_left (le_trans h1 h3) (le_of_lt (hlam_pos y hy))
            linarith only [h4]
        _ ≤ (1 / 2 : ℝ) * (M2 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hM2_sum (by norm_num)
        _ = M2 / (2 * (n : ℝ) ^ 2) := by ring
    have hsum_g : ∑ y ∈ S j, lam y * g y = (n : ℝ) * (sp * sm - 1) := by
      have h1 : ∑ y ∈ S j, lam y * (lam y / ν j y) = sp * sm := by
        have hpt : ∀ y ∈ S j, lam y * (lam y / ν j y) = sm * (lam y * Real.exp (U y)) := fun y hy => by
          have h2 : lam y / ν j y = sm * Real.exp (U y) := by
            have hinv : lam y / ν j y = (ν j y / lam y)⁻¹ := (inv_div _ _).symm
            rw [hinv, hrat y hy, inv_div, Real.exp_neg, div_inv_eq_mul]
          rw [h2]; ring
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]; dsimp [sp]; ring
      have hpull : ∑ y ∈ S j, lam y * g y = (n : ℝ) * ∑ y ∈ S j, lam y * (lam y / ν j y - 1) := by
        dsimp [g]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      rw [hpull]
      congr 1
      have : ∑ y ∈ S j, lam y * (lam y / ν j y - 1) = (∑ y ∈ S j, lam y * (lam y / ν j y)) - ∑ y ∈ S j, lam y := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [this, h1, hlam_sum]
    have hprod_id : sp * sm - 1 = -ubar ^ 2 + rp + rm + ubar * (rm - rp) + rp * rm := by
      dsimp [rp, rm]; ring
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hCexp_nn2 : 0 ≤ Cexp := by
      have h1 : 0 < 1 - Real.exp (c0 - r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0]; linarith only [hr0]))
      have h2 : 0 < 1 - Real.exp (c0 - 1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0]; linarith only [hr0, hr1]))
      dsimp [Cexp]; positivity
    have hM1_nn : 0 ≤ M1 := by dsimp [M1]; positivity
    have hM2_nn : 0 ≤ M2 := by dsimp [M2]; positivity
    have hsp_err : |sp * sm - 1| ≤ M3 / (n : ℝ) ^ 2 := by
      rw [hprod_id]
      have h1 : |(-ubar ^ 2 + rp + rm) + (ubar * (rm - rp) + rp * rm)| ≤
          |ubar| ^ 2 + |rp| + |rm| + |ubar| * (|rm| + |rp|) + |rp| * |rm| := by
        calc |(-ubar ^ 2 + rp + rm) + (ubar * (rm - rp) + rp * rm)|
            ≤ |-ubar ^ 2 + rp + rm| + |ubar * (rm - rp) + rp * rm| := abs_add_le _ _
          _ ≤ (|-ubar ^ 2 + rp| + |rm|) + (|ubar * (rm - rp)| + |rp * rm|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ ≤ (|-ubar ^ 2| + |rp| + |rm|) + (|ubar| * (|rm| + |rp|) + |rp| * |rm|) := by
              have ha := abs_add_le (-ubar ^ 2) rp
              have hb : |ubar * (rm - rp)| ≤ |ubar| * (|rm| + |rp|) := by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
              have hc : |rp * rm| = |rp| * |rm| := abs_mul _ _
              linarith only [ha, hb, hc]
          _ = |ubar| ^ 2 + |rp| + |rm| + |ubar| * (|rm| + |rp|) + |rp| * |rm| := by rw [abs_neg, abs_pow]; ring
      have hu2 : |ubar| ^ 2 ≤ M1 ^ 2 / (n : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hubar 2; rwa [div_pow] at this
      have hur : |ubar| * (|rm| + |rp|) ≤ (M1 * M2) / (n : ℝ) ^ 2 := by
        have hsumr : |rm| + |rp| ≤ M2 / (n : ℝ) ^ 2 := by
          have h2 : M2 / (2 * (n : ℝ) ^ 2) + M2 / (2 * (n : ℝ) ^ 2) = M2 / (n : ℝ) ^ 2 := by ring
          linarith only [hrm, hrp, h2]
        have hmul := mul_le_mul hubar hsumr (add_nonneg (abs_nonneg _) (abs_nonneg _)) (div_nonneg hM1_nn (le_of_lt hnpos))
        have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith only [hn1, sq_nonneg (n : ℝ)]
        calc |ubar| * (|rm| + |rp|) ≤ (M1 / (n : ℝ)) * (M2 / (n : ℝ) ^ 2) := hmul
          _ = (M1 * M2) / (n : ℝ) ^ 3 := by ring
          _ ≤ (M1 * M2) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (mul_nonneg hM1_nn hM2_nn) (sq_pos_of_pos hnpos) hden
      have hrr : |rp| * |rm| ≤ (M2 ^ 2 / 4) / (n : ℝ) ^ 2 := by
        have hmul := mul_le_mul hrp hrm (abs_nonneg _) (div_nonneg hM2_nn (by positivity))
        have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
          have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
          nlinarith only [hn2, sq_nonneg (n : ℝ)]
        calc |rp| * |rm| ≤ (M2 / (2 * (n : ℝ) ^ 2)) * (M2 / (2 * (n : ℝ) ^ 2)) := hmul
          _ = (M2 ^ 2 / 4) / (n : ℝ) ^ 4 := by ring
          _ ≤ (M2 ^ 2 / 4) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hnpos) hden
      have hsplit : -ubar ^ 2 + rp + rm + ubar * (rm - rp) + rp * rm = (-ubar ^ 2 + rp + rm) + (ubar * (rm - rp) + rp * rm) := by ring
      have hM3_eq : M3 / (n : ℝ) ^ 2 = M1 ^ 2 / (n : ℝ) ^ 2 + M2 / (2 * (n : ℝ) ^ 2) + M2 / (2 * (n : ℝ) ^ 2) +
          (M1 * M2) / (n : ℝ) ^ 2 + (M2 ^ 2 / 4) / (n : ℝ) ^ 2 := by dsimp [M3]; ring
      rw [hsplit, hM3_eq]; linarith only [h1, hu2, hrp, hrm, hur, hrr]
    rw [hsum_g, abs_mul, abs_of_pos hnpos]
    calc (n : ℝ) * |sp * sm - 1| ≤ (n : ℝ) * (M3 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsp_err (le_of_lt hnpos)
      _ = M3 / (n : ℝ) := by field_simp [ne_of_gt hnpos]
  have hv2 := (hvar g).2
  have hterm_le : ∀ i ∈ G0,
      ((n : ℝ) * ((∑ y ∈ S j, lam y * adjInd c j i y) - colMean c j (S j) (ν j) i)) ^ 2 ≤
      ((∑ y ∈ S j, ν j y * g y * (adjInd c j i y - p j - β j)) / (colMean c j (S j) (ν j) i - p j - β j)) ^ 2 := by
    intro i hi
    have hzi_pos : 0 < colMean c j (S j) (ν j) i - p j - β j := (Finset.mem_filter.mp hi).2 j hj
    have hm_le1 : colMean c j (S j) (ν j) i ≤ 1 := by
      unfold colMean adjInd
      calc ∑ y ∈ S j, ν j y * (if y ≠ i ∧ c i y = j then (1 : ℝ) else 0)
          ≤ ∑ y ∈ S j, ν j y := Finset.sum_le_sum fun y _ => by split_ifs <;> linarith only [(hdom.1 j y).1]
        _ = 1 := (hdom.2.1 j hj).1
    have hzi_lt1 : colMean c j (S j) (ν j) i - p j - β j ≤ 1 := by
      linarith only [hm_le1, hp0j, hβpos j hj]
    have hnum_eq : ∑ y ∈ S j, ν j y * g y * (adjInd c j i y - p j - β j) =
        (n : ℝ) * ((∑ y ∈ S j, lam y * adjInd c j i y) - colMean c j (S j) (ν j) i) := by
      have h1 : ∀ y ∈ S j, ν j y * g y * (adjInd c j i y - p j - β j) =
          (n : ℝ) * ((lam y - ν j y) * adjInd c j i y - (p j + β j) * (lam y - ν j y)) := fun y hy => by
        dsimp [g]; field_simp [ne_of_gt (hνpos j hj y hy)]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdiff0 : ∑ y ∈ S j, (lam y - ν j y) = 0 := by
        rw [Finset.sum_sub_distrib, hlam_sum, (hdom.2.1 j hj).1, sub_self]
      rw [hdiff0, mul_zero, sub_zero]
      congr 1; unfold colMean; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hnum_eq, div_pow, le_div_iff₀ (sq_pos_of_pos hzi_pos)]
    have hsq1 : (colMean c j (S j) (ν j) i - p j - β j) ^ 2 ≤ 1 := by nlinarith only [hzi_pos, hzi_lt1]
    nlinarith only [hsq1, sq_nonneg ((n : ℝ) * ((∑ y ∈ S j, lam y * adjInd c j i y) - colMean c j (S j) (ν j) i))]
  have hμ_nn : ∀ i ∈ G0, 0 ≤ μ i := fun i _ =>
    div_nonneg (Finset.prod_nonneg fun m _ => pow_nonneg (mul_nonneg (hdom.2.2.2 m).1 (le_max_left _ _)) n) (le_of_lt hV_pos)
  have hsum_le : ∑ i ∈ G0, μ i * ((n : ℝ) * ((∑ y ∈ S j, lam y * adjInd c j i y) - colMean c j (S j) (ν j) i)) ^ 2 ≤
      ((q - 1) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * (g y) ^ 2) +
      (((n : ℝ) - q) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * g y) ^ 2 :=
    le_trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hterm_le i hi) (hμ_nn i hi)) hv2
  have hq1_bd : (q - 1) / ((n : ℝ) - 1) ≤ 4 * L j / (n : ℝ) ^ 2 := by
    have hn2L : 2 * L j ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_big
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hq1_eq : q - 1 = L j / ((n : ℝ) - L j) := by dsimp [q]; field_simp [ne_of_gt hnL]; ring
    rw [hq1_eq, div_div, div_le_div_iff₀ (mul_pos hnL (by linarith only [hn3R])) (sq_pos_of_pos hnpos)]
    have h1 : (n : ℝ) / 2 ≤ (n : ℝ) - L j := by linarith only [hn2L]
    have h2 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith only [hn3R]
    have h3 : (n : ℝ) ^ 2 ≤ 4 * (((n : ℝ) - L j) * ((n : ℝ) - 1)) := by nlinarith only [h1, h2, hnpos]
    nlinarith only [h3, hLj0]
  have hnq_le1 : ((n : ℝ) - q) / ((n : ℝ) - 1) ≤ 1 := by
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div hnL]; linarith only [hLj0]
    rw [div_le_one (by linarith only [hn3R])]; linarith only [hq1]
  have hnq_nn : 0 ≤ ((n : ℝ) - q) / ((n : ℝ) - 1) := by
    have hn2L : 2 * L j ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_big
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hq2 : q ≤ 2 := by dsimp [q]; rw [div_le_iff₀ hnL]; linarith only [hn2L]
    exact div_nonneg (by linarith only [hn3R, hq2]) (by linarith only [hn3R])
  have hg_mean_sq : (∑ y ∈ S j, lam y * g y) ^ 2 ≤ M3 ^ 2 / (n : ℝ) ^ 2 := by
    rw [← sq_abs (∑ y ∈ S j, lam y * g y)]
    have := pow_le_pow_left₀ (abs_nonneg _) hg_mean 2; rwa [div_pow] at this
  have hgl2_nn : 0 ≤ ∑ y ∈ S j, lam y * (g y) ^ 2 :=
    Finset.sum_nonneg fun y hy => mul_nonneg (le_of_lt (hlam_pos y hy)) (sq_nonneg _)
  have ht1 : ((q - 1) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * (g y) ^ 2) ≤ (4 * L j / (n : ℝ) ^ 2) * (8 * M2 + 2 * M1 ^ 2) :=
    mul_le_mul hq1_bd hg_l2 hgl2_nn (by positivity)
  have ht2 : (((n : ℝ) - q) / ((n : ℝ) - 1)) * (∑ y ∈ S j, lam y * g y) ^ 2 ≤ 1 * (M3 ^ 2 / (n : ℝ) ^ 2) :=
    mul_le_mul hnq_le1 hg_mean_sq (sq_nonneg _) zero_le_one
  calc ∑ i ∈ G0, μ i * ((n : ℝ) * ((∑ y ∈ S j, lam y * adjInd c j i y) - colMean c j (S j) (ν j) i)) ^ 2
      ≤ (4 * L j / (n : ℝ) ^ 2) * (8 * M2 + 2 * M1 ^ 2) + 1 * (M3 ^ 2 / (n : ℝ) ^ 2) := by linarith
    _ = (4 * L j * (8 * M2 + 2 * M1 ^ 2) + M3 ^ 2) / (n : ℝ) ^ 2 := by ring

private lemma ratio_id_alg (z0 p0 b0 : ℝ) (hz0 : z0 ≠ 0) (hb0 : b0 ≠ 0) (h20 : 2 * b0 + p0 ≠ 0) :
    ((z0 + p0 + b0) / z0) / (2 + p0 / b0) - 1 = ((1 + p0 / b0) / (2 + p0 / b0)) * (b0 / z0 - 1) := by
  have h2eq : (2 : ℝ) + p0 / b0 = (2 * b0 + p0) / b0 := by
    rw [add_div, mul_div_cancel_right₀ _ hb0]
  have h1eq : (1 : ℝ) + p0 / b0 = (b0 + p0) / b0 := by
    rw [add_div, div_self hb0]
  rw [h2eq, h1eq, div_div_div_cancel_right₀ hb0]
  have hden : z0 * (2 * b0 + p0) ≠ 0 := mul_ne_zero hz0 h20
  apply mul_right_cancel₀ hden
  have hL : (((z0 + p0 + b0) / z0) / ((2 * b0 + p0) / b0) - 1) * (z0 * (2 * b0 + p0)) =
      (z0 + p0 + b0) * b0 - z0 * (2 * b0 + p0) := by
    rw [sub_mul, one_mul, div_div_eq_mul_div]
    have h1 : (z0 + p0 + b0) / z0 * b0 / (2 * b0 + p0) * (z0 * (2 * b0 + p0)) = (z0 + p0 + b0) * b0 := by
      calc (z0 + p0 + b0) / z0 * b0 / (2 * b0 + p0) * (z0 * (2 * b0 + p0))
          = ((z0 + p0 + b0) / z0 * z0) * b0 * ((2 * b0 + p0) / (2 * b0 + p0)) := by ring
        _ = (z0 + p0 + b0) * b0 := by rw [div_mul_cancel₀ _ hz0, div_self h20, mul_one]
    rw [h1]
  have hR : ((b0 + p0) / (2 * b0 + p0) * (b0 / z0 - 1)) * (z0 * (2 * b0 + p0)) =
      (b0 + p0) * (b0 - z0) := by
    have h1 : (b0 / z0 - 1) * z0 = b0 - z0 := by rw [sub_mul, div_mul_cancel₀ _ hz0, one_mul]
    calc ((b0 + p0) / (2 * b0 + p0) * (b0 / z0 - 1)) * (z0 * (2 * b0 + p0))
        = ((b0 + p0) / (2 * b0 + p0) * (2 * b0 + p0)) * ((b0 / z0 - 1) * z0) := by ring
      _ = (b0 + p0) * (b0 - z0) := by rw [div_mul_cancel₀ _ h20, h1]
  rw [hL, hR]; ring

private lemma row_id_alg (a b d e f g0 : ℝ) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    a * b * g0 / d = a * (e * f * g0) * ((b / d) / f) / e := by
  field_simp [hd, he, hf]

private lemma col_shift_concentration
    {X0 W : Finset (Fin N)}
    {X : Finset (Fin N)} {Y : Fin 3 → Finset (Fin N)} {h : Fin 3 → ℕ}
    {S : Fin 3 → Finset (Fin N)} {ν : Fin 3 → Fin N → ℝ} {β : Fin 3 → ℝ}
    (hL : ∀ j ∈ I, 0 < L j ∧ L j < (n : ℝ)) (hn16 : 16 ≤ n)
    (hw : MultiWalk c I X0 (fun _ => W) h X Y)
    (hS : ∀ j ∈ I, S j ⊆ Y j ∧ (S j).Nonempty)
    (hdom : (ν, β) ∈ multiDom I S) (hV_pos : 0 < multiV c I p n X S ν β)
    (hβpos : ∀ j ∈ I, 0 < β j)
    (hglob : ∀ (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)) (h' : Fin 3 → ℕ)
      (S' : Fin 3 → Finset (Fin N)) (ν' : Fin 3 → Fin N → ℝ) (β' : Fin 3 → ℝ),
      MultiWalk c I X0 (fun _ => W) h' X' Y' →
      (∀ j ∈ I, S' j ⊆ Y' j ∧ (S' j).Nonempty) →
      (ν', β') ∈ multiDom I S' →
      multiObj c I p L u η n X' h' S' ν' β' ≤ multiObj c I p L u η n X h S ν β)
    {j : Fin 3} (hj : j ∈ I) (hp0j : 0 < p j) :
    let V := multiV c I p n X S ν β
    let G0 := X.filter fun i => ∀ m ∈ I, 0 < colMean c m (S m) (ν m) i - p m - β m
    let μ : Fin N → ℝ := fun i => (∏ m ∈ I, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n) / V
    let ρ : Fin N → ℝ := fun i => (colMean c j (S j) (ν j) i / (colMean c j (S j) (ν j) i - p j - β j)) / (2 + p j / β j)
    ∑ i ∈ G0.filter (fun i => (n : ℝ) ^ (-(1 / 4 : ℝ)) < |ρ i - 1|), μ i ≤ 12 / Real.sqrt (n : ℝ) := by
  intro V G0 μ ρ
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hμ_nn : ∀ i ∈ G0, 0 ≤ μ i := fun i _ =>
    div_nonneg (Finset.prod_nonneg fun m _ => pow_nonneg (mul_nonneg (hdom.2.2.2 m).1 (le_max_left _ _)) n) (le_of_lt hV_pos)
  have hshift : ∀ τ : ℝ, -1 < τ → τ < 1 →
      ∑ i ∈ G0, μ i * ((1 + τ) * max 0 (1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n ≤ 1 := by
    intro τ hτl hτu
    by_cases hle1 : (1 + τ) * β j ≤ 1
    · set β' : Fin 3 → ℝ := Function.update β j ((1 + τ) * β j)
      have hdom' : (ν, β') ∈ multiDom I S := by
        refine ⟨hdom.1, hdom.2.1, hdom.2.2.1, fun m => ?_⟩
        by_cases hmj : m = j
        · subst hmj; simp only [β', Function.update_self]
          exact ⟨mul_nonneg (by linarith) (le_of_lt (hβpos m hj)), hle1⟩
        · simp only [β', Function.update_of_ne hmj]; exact hdom.2.2.2 m
      have hMle := hglob X Y h S ν β' hw hS hdom'
      unfold multiObj at hMle
      have hprod_pos : 0 < ∏ m ∈ I, (∑ y ∈ S m, (ν m y) ^ ((n : ℝ) / ((n : ℝ) - L m))) ^ (-((n : ℝ) - L m)) *
          ((S m).card : ℝ) ^ (-η) :=
        Finset.prod_pos fun m hm => by
          have hqm : 0 < (n : ℝ) / ((n : ℝ) - L m) := div_pos (lt_trans (hL m hm).1 (hL m hm).2) (sub_pos.mpr (hL m hm).2)
          have hls := lq_sum_pos (hS m hm).2 (fun y _ => (hdom.1 m y).1) (hdom.2.1 m hm).1 hqm
          have hcm : (0 : ℝ) < (S m).card := by exact_mod_cast (hS m hm).2.card_pos
          exact mul_pos (Real.rpow_pos_of_pos hls _) (Real.rpow_pos_of_pos hcm _)
      have hVle : multiV c I p n X S ν β' ≤ V :=
        le_of_mul_le_mul_left (le_of_mul_le_mul_right hMle hprod_pos) (Real.exp_pos _)
      have hG0_le : ∑ i ∈ G0, ∏ m ∈ I, (β' m * max 0 (colMean c m (S m) (ν m) i - p m - β' m)) ^ n ≤
          multiV c I p n X S ν β' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.prod_nonneg fun m _ => pow_nonneg (mul_nonneg (hdom'.2.2.2 m).1 (le_max_left _ _)) n
      have hrew : V * ∑ i ∈ G0, μ i * ((1 + τ) * max 0 (1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n =
          ∑ i ∈ G0, ∏ m ∈ I, (β' m * max 0 (colMean c m (S m) (ν m) i - p m - β' m)) ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
        have hzi : ∀ m ∈ I, 0 < colMean c m (S m) (ν m) i - p m - β m := (Finset.mem_filter.mp hi).2
        have hVμ : V * μ i = ∏ m ∈ I, (β m * (colMean c m (S m) (ν m) i - p m - β m)) ^ n := by
          dsimp [μ]; rw [mul_div_cancel₀ _ (ne_of_gt hV_pos)]
          refine Finset.prod_congr rfl fun m hm => by rw [max_eq_right (le_of_lt (hzi m hm))]
        rw [← mul_assoc, hVμ, ← Finset.mul_prod_erase I _ hj, ← Finset.mul_prod_erase I _ hj]
        have hrest : ∏ m ∈ I.erase j, (β' m * max 0 (colMean c m (S m) (ν m) i - p m - β' m)) ^ n =
            ∏ m ∈ I.erase j, (β m * (colMean c m (S m) (ν m) i - p m - β m)) ^ n := by
          refine Finset.prod_congr rfl fun m hm => ?_
          have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
          have hmI : m ∈ I := (Finset.mem_erase.mp hm).2
          simp only [β', Function.update_of_ne hmj, max_eq_right (le_of_lt (hzi m hmI))]
        rw [hrest, show β' j = (1 + τ) * β j by simp [β']]
        have hj_eq : (β j * (colMean c j (S j) (ν j) i - p j - β j)) ^ n *
            ((1 + τ) * max 0 (1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n =
            ((1 + τ) * β j * max 0 (colMean c j (S j) (ν j) i - p j - (1 + τ) * β j)) ^ n := by
          rw [← mul_pow]; congr 1
          have hz := hzi j hj
          have hmax : (colMean c j (S j) (ν j) i - p j - β j) * max 0 (1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j)) =
              max 0 (colMean c j (S j) (ν j) i - p j - (1 + τ) * β j) := by
            have hlin : (colMean c j (S j) (ν j) i - p j - β j) * (1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j)) =
                colMean c j (S j) (ν j) i - p j - (1 + τ) * β j := by field_simp [ne_of_gt hz]; ring
            rcases le_total 0 (1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j)) with h | h
            · rw [max_eq_right h, hlin, max_eq_right (by nlinarith only [h, hz, hlin])]
            · rw [max_eq_left h, mul_zero, max_eq_left (by nlinarith only [h, hz, hlin])]
          calc β j * (colMean c j (S j) (ν j) i - p j - β j) *
                ((1 + τ) * max 0 (1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j)))
              = (1 + τ) * β j * ((colMean c j (S j) (ν j) i - p j - β j) *
                max 0 (1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j))) := by ring
            _ = (1 + τ) * β j * max 0 (colMean c j (S j) (ν j) i - p j - (1 + τ) * β j) := by rw [hmax]
        linear_combination (∏ m ∈ I.erase j, (β m * (colMean c m (S m) (ν m) i - p m - β m)) ^ n) * hj_eq
      have htot : V * ∑ i ∈ G0, μ i * ((1 + τ) * max 0 (1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n ≤ V * 1 := by
        linarith
      exact le_of_mul_le_mul_left htot hV_pos
    ·
      push Not at hle1
      have hzero : ∑ i ∈ G0, μ i * ((1 + τ) * max 0 (1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hzi : 0 < colMean c j (S j) (ν j) i - p j - β j := (Finset.mem_filter.mp hi).2 j hj
        have hm_le1 : colMean c j (S j) (ν j) i ≤ 1 := by
          unfold colMean adjInd
          calc ∑ y ∈ S j, ν j y * (if y ≠ i ∧ c i y = j then (1 : ℝ) else 0)
              ≤ ∑ y ∈ S j, ν j y := Finset.sum_le_sum fun y _ => by split_ifs <;> linarith [(hdom.1 j y).1]
            _ = 1 := (hdom.2.1 j hj).1
        have hneg : 1 - τ * β j / (colMean c j (S j) (ν j) i - p j - β j) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hzi]; linarith
        rw [max_eq_left hneg, mul_zero, zero_pow (by omega), mul_zero]
      rw [hzero]; exact zero_le_one
  set ε : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))
  set θ : ℝ := ε / 2
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hnpos _
  have hε_le : ε ≤ 1 / 2 := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 16) h16 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    have h16eq : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
      have h4 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul (by norm_num), show (4 : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
    linarith
  have hε2 : ε ^ 2 = 1 / Real.sqrt (n : ℝ) := by
    have h1 : ε ^ 2 = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]; congr 1; norm_num
    have h2 : 1 / Real.sqrt (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (le_of_lt hnpos)]
    rw [h1, h2]
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  set S_lo := G0.filter fun i => β j / (colMean c j (S j) (ν j) i - p j - β j) ≤ 1 - ε
  have hSlo : ∑ i ∈ S_lo, μ i ≤ 4 / Real.sqrt (n : ℝ) := by
    have h1 := hshift θ (by linarith) hθ_lt1
    have hlow : (1 + (n : ℝ) * (ε ^ 2 / 4)) * ∑ i ∈ S_lo, μ i ≤
        ∑ i ∈ G0, μ i * ((1 + θ) * max 0 (1 - θ * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n := by
      calc (1 + (n : ℝ) * (ε ^ 2 / 4)) * ∑ i ∈ S_lo, μ i
          = ∑ i ∈ S_lo, μ i * (1 + (n : ℝ) * (ε ^ 2 / 4)) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ i ∈ S_lo, μ i * ((1 + θ) * max 0 (1 - θ * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ_nn i (Finset.filter_subset _ _ hi))
            have hle_i : β j / (colMean c j (S j) (ν j) i - p j - β j) ≤ 1 - ε := (Finset.mem_filter.mp hi).2
            have hbase : 1 + ε ^ 2 / 4 ≤ (1 + θ) * max 0 (1 - θ * β j / (colMean c j (S j) (ν j) i - p j - β j)) := by
              have harg : 1 - θ * (1 - ε) ≤ 1 - θ * β j / (colMean c j (S j) (ν j) i - p j - β j) := by
                rw [mul_div_assoc]; nlinarith
              have hm := le_trans harg (le_max_right 0 _)
              have hprod : (1 + θ) * (1 - θ * (1 - ε)) = 1 + ε ^ 2 / 4 + ε ^ 3 / 4 := by dsimp [θ]; ring
              have : 0 ≤ ε ^ 3 / 4 := by positivity
              nlinarith
            calc 1 + (n : ℝ) * (ε ^ 2 / 4)
                ≤ (1 + ε ^ 2 / 4) ^ n := one_add_mul_le_pow (by linarith [sq_nonneg ε]) n
              _ ≤ ((1 + θ) * max 0 (1 - θ * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n :=
                  pow_le_pow_left₀ (by positivity) hbase n
        _ ≤ ∑ i ∈ G0, μ i * ((1 + θ) * max 0 (1 - θ * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ =>
              mul_nonneg (hμ_nn i hi) (pow_nonneg (mul_nonneg (by linarith) (le_max_left _ _)) n)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hden_ge : Real.sqrt (n : ℝ) / 4 ≤ 1 + (n : ℝ) * (ε ^ 2 / 4) := by
      rw [hε2]
      have hsq : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
        rw [div_eq_iff (ne_of_gt hsqrt_pos), Real.mul_self_sqrt (le_of_lt hnpos)]
      have h2 : (n : ℝ) * (1 / Real.sqrt (n : ℝ) / 4) = Real.sqrt (n : ℝ) / 4 := by
        rw [show (n : ℝ) * (1 / Real.sqrt (n : ℝ) / 4) = ((n : ℝ) / Real.sqrt (n : ℝ)) / 4 by ring, hsq]
      linarith
    have hsum_nn : 0 ≤ ∑ i ∈ S_lo, μ i := Finset.sum_nonneg fun i hi => hμ_nn i (Finset.filter_subset _ _ hi)
    have hbound : (Real.sqrt (n : ℝ) / 4) * ∑ i ∈ S_lo, μ i ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hden_ge hsum_nn) (le_trans hlow h1)
    rw [le_div_iff₀ hsqrt_pos]; linarith
  set S_hi := G0.filter fun i => 1 + ε ≤ β j / (colMean c j (S j) (ν j) i - p j - β j)
  have hShi : ∑ i ∈ S_hi, μ i ≤ 8 / Real.sqrt (n : ℝ) := by
    have h1 := hshift (-θ) (by linarith) (by linarith)
    have hlow : (1 + (n : ℝ) * (ε ^ 2 / 8)) * ∑ i ∈ S_hi, μ i ≤
        ∑ i ∈ G0, μ i * ((1 + (-θ)) * max 0 (1 - (-θ) * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n := by
      calc (1 + (n : ℝ) * (ε ^ 2 / 8)) * ∑ i ∈ S_hi, μ i
          = ∑ i ∈ S_hi, μ i * (1 + (n : ℝ) * (ε ^ 2 / 8)) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ i ∈ S_hi, μ i * ((1 + (-θ)) * max 0 (1 - (-θ) * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ_nn i (Finset.filter_subset _ _ hi))
            have hge_i : 1 + ε ≤ β j / (colMean c j (S j) (ν j) i - p j - β j) := (Finset.mem_filter.mp hi).2
            have hbase : 1 + ε ^ 2 / 8 ≤ (1 + (-θ)) * max 0 (1 - (-θ) * β j / (colMean c j (S j) (ν j) i - p j - β j)) := by
              have harg : 1 + θ * (1 + ε) ≤ 1 - (-θ) * β j / (colMean c j (S j) (ν j) i - p j - β j) := by
                rw [neg_mul, neg_div, sub_neg_eq_add, mul_div_assoc]; nlinarith
              have hm := le_trans harg (le_max_right 0 _)
              have hprod : (1 + (-θ)) * (1 + θ * (1 + ε)) = 1 + ε ^ 2 / 4 - ε ^ 3 / 4 := by dsimp [θ]; ring
              have : ε ^ 3 / 4 ≤ ε ^ 2 / 8 := by nlinarith [sq_nonneg ε]
              nlinarith
            calc 1 + (n : ℝ) * (ε ^ 2 / 8)
                ≤ (1 + ε ^ 2 / 8) ^ n := one_add_mul_le_pow (by linarith [sq_nonneg ε]) n
              _ ≤ ((1 + (-θ)) * max 0 (1 - (-θ) * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n :=
                  pow_le_pow_left₀ (by positivity) hbase n
        _ ≤ ∑ i ∈ G0, μ i * ((1 + (-θ)) * max 0 (1 - (-θ) * β j / (colMean c j (S j) (ν j) i - p j - β j))) ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ =>
              mul_nonneg (hμ_nn i hi) (pow_nonneg (mul_nonneg (by linarith) (le_max_left _ _)) n)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hden_ge : Real.sqrt (n : ℝ) / 8 ≤ 1 + (n : ℝ) * (ε ^ 2 / 8) := by
      rw [hε2]
      have hsq : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
        rw [div_eq_iff (ne_of_gt hsqrt_pos), Real.mul_self_sqrt (le_of_lt hnpos)]
      have h2 : (n : ℝ) * (1 / Real.sqrt (n : ℝ) / 8) = Real.sqrt (n : ℝ) / 8 := by
        rw [show (n : ℝ) * (1 / Real.sqrt (n : ℝ) / 8) = ((n : ℝ) / Real.sqrt (n : ℝ)) / 8 by ring, hsq]
      linarith
    have hsum_nn : 0 ≤ ∑ i ∈ S_hi, μ i := Finset.sum_nonneg fun i hi => hμ_nn i (Finset.filter_subset _ _ hi)
    have hbound : (Real.sqrt (n : ℝ) / 8) * ∑ i ∈ S_hi, μ i ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hden_ge hsum_nn) (le_trans hlow h1)
    rw [le_div_iff₀ hsqrt_pos]; linarith
  have hsub : G0.filter (fun i => ε < |ρ i - 1|) ⊆ S_lo ∪ S_hi := by
    intro i hi
    have hiG0 : i ∈ G0 := (Finset.mem_filter.mp hi).1
    have hρgt : ε < |ρ i - 1| := (Finset.mem_filter.mp hi).2
    have hzi : 0 < colMean c j (S j) (ν j) i - p j - β j := (Finset.mem_filter.mp hiG0).2 j hj
    have hρ_le : |ρ i - 1| ≤ |β j / (colMean c j (S j) (ν j) i - p j - β j) - 1| := by
      have hpb : 0 < p j / β j := div_pos hp0j (hβpos j hj)
      have hratio_id : ρ i - 1 = ((1 + p j / β j) / (2 + p j / β j)) * (β j / (colMean c j (S j) (ν j) i - p j - β j) - 1) := by
        set mi : ℝ := colMean c j (S j) (ν j) i
        set zi : ℝ := mi - p j - β j
        have hmi_eq : mi = zi + p j + β j := by dsimp [zi]; ring
        have h2b : 2 * β j + p j ≠ 0 := by linarith only [hp0j, hβpos j hj]
        change (mi / zi) / (2 + p j / β j) - 1 = ((1 + p j / β j) / (2 + p j / β j)) * (β j / zi - 1)
        rw [hmi_eq]
        exact ratio_id_alg zi (p j) (β j) (ne_of_gt hzi) (ne_of_gt (hβpos j hj)) h2b
      rw [hratio_id, abs_mul, abs_of_pos (div_pos (by linarith only [hpb]) (by linarith only [hpb]))]
      have hfac_le1 : (1 + p j / β j) / (2 + p j / β j) ≤ 1 := (div_le_one (by linarith only [hpb])).mpr (by linarith only [hpb])
      nlinarith [abs_nonneg (β j / (colMean c j (S j) (ν j) i - p j - β j) - 1)]
    have hab : ε < |β j / (colMean c j (S j) (ν j) i - p j - β j) - 1| := lt_of_lt_of_le hρgt hρ_le
    rw [lt_abs] at hab
    rw [Finset.mem_union]; rcases hab with h1 | h1
    · exact Or.inr (Finset.mem_filter.mpr ⟨hiG0, by linarith⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hiG0, by linarith⟩)
  calc ∑ i ∈ G0.filter (fun i => ε < |ρ i - 1|), μ i
      ≤ ∑ i ∈ S_lo ∪ S_hi, μ i := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => by
          rcases Finset.mem_union.mp hi with h1 | h1 <;> exact hμ_nn i (Finset.filter_subset _ _ h1)
    _ ≤ (∑ i ∈ S_lo, μ i) + (∑ i ∈ S_hi, μ i) := by
          have hu := Finset.sum_union_inter (s₁ := S_lo) (s₂ := S_hi) (f := μ)
          have hinter : 0 ≤ ∑ i ∈ S_lo ∩ S_hi, μ i := Finset.sum_nonneg fun i hi =>
            hμ_nn i (Finset.filter_subset _ _ (Finset.mem_inter.mp hi).1)
          linarith
    _ ≤ 4 / Real.sqrt (n : ℝ) + 8 / Real.sqrt (n : ℝ) := add_le_add hSlo hShi
    _ = 12 / Real.sqrt (n : ℝ) := by ring

private lemma tilt_col_norm_bound
    {S : Finset (Fin N)} {ν : Fin N → ℝ} {pj Lj : ℝ} {j : Fin 3} {v : Fin N} {tj : ℝ}
    {Ctv : ℝ}
    (hS : S.Nonempty) (hp0 : 0 < pj) (hp1 : pj < 1) (hL0 : 0 < Lj) (hn2L : 2 * Lj ≤ (n : ℝ)) (hn3 : 3 ≤ n)
    (hνpos : ∀ y ∈ S, 0 < ν y) (hνsum : ∑ y ∈ S, ν y = 1)
    (hm_gt : pj < colMean c j S ν v)
    (ht_lo : -pj / (1 - pj) ≤ tj) (ht_hi : tj ≤ 1) (hCtv_nn : 0 ≤ Ctv)
    (htv : ∑ y ∈ S, |(ν y) ^ ((n : ℝ) / ((n : ℝ) - Lj)) / (∑ z ∈ S, (ν z) ^ ((n : ℝ) / ((n : ℝ) - Lj))) - ν y| ≤ Ctv / (n : ℝ))
    (hlam_err : |(n : ℝ) * ((∑ y ∈ S, ((ν y) ^ ((n : ℝ) / ((n : ℝ) - Lj)) /
        (∑ z ∈ S, (ν z) ^ ((n : ℝ) / ((n : ℝ) - Lj)))) * adjInd c j v y) - colMean c j S ν v)| ≤
        (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    let mv := colMean c j S ν v
    let g : Fin N → ℝ := fun y => 1 + tj * (adjInd c j v y / mv - 1)
    let T := S.filter fun y => 0 < g y
    let q : ℝ := (n : ℝ) / ((n : ℝ) - Lj)
    let Γ : ℝ := max (1 / pj) (1 / (1 - pj))
    let Λ : ℝ := max (4 * Real.exp (-2)) (Γ ^ 2 * (Real.log Γ) ^ 2)
    let Mxl : ℝ := max (Real.exp (-1)) (Γ * Real.log Γ)
    T.Nonempty ∧
    (∀ y ∈ S, 0 ≤ g y ∧ g y ≤ Γ) ∧
    (∑ y ∈ S, ν y * g y = 1) ∧
    ((∑ y ∈ T, (ν y * g y) ^ q) / (∑ y ∈ S, (ν y) ^ q)) ^ ((n : ℝ) - Lj) ≤
      Real.exp (Lj * divK pj tj + (Γ / pj + Lj * Mxl * Ctv + Λ * Lj ^ 2) / Real.sqrt (n : ℝ)) := by
  intro mv g T q Γ Λ Mxl
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnL : 0 < (n : ℝ) - Lj := by linarith
  have hqpos : 0 < q := div_pos hnpos hnL
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div hnL]; linarith
  have hq2 : q ≤ 2 := by dsimp [q]; rw [div_le_iff₀ hnL]; linarith
  have h1p : 0 < 1 - pj := sub_pos.mpr hp1
  have hmv_pos : 0 < mv := lt_trans hp0 hm_gt
  have hmv_le1 : mv ≤ 1 := by
    dsimp [mv, colMean, adjInd]
    calc ∑ y ∈ S, ν y * (if y ≠ v ∧ c v y = j then (1 : ℝ) else 0)
        ≤ ∑ y ∈ S, ν y := Finset.sum_le_sum fun y hy => by split_ifs <;> linarith [hνpos y hy]
      _ = 1 := hνsum
  have hΓ2 : 2 ≤ Γ := by
    rcases le_total pj (1 / 2) with h | h
    · have : 2 ≤ 1 / pj := by rw [le_div_iff₀ hp0]; linarith
      exact le_trans this (le_max_left _ _)
    · have : 2 ≤ 1 / (1 - pj) := by rw [le_div_iff₀ h1p]; linarith
      exact le_trans this (le_max_right _ _)
  have hg_bd : ∀ y ∈ S, 0 ≤ g y ∧ g y ≤ Γ := fun y _ => by
    dsimp [g, adjInd]; split_ifs
    · have h1m_nn : 0 ≤ 1 / mv - 1 := by rw [sub_nonneg, one_le_div hmv_pos]; exact hmv_le1
      have h1m_lt : 1 / mv - 1 < (1 - pj) / pj := by
        rw [div_sub_one (ne_of_gt hmv_pos), div_lt_div_iff₀ hmv_pos hp0]; nlinarith
      constructor
      · rcases le_total 0 tj with ht | ht
        · nlinarith
        · have h1 : -pj / (1 - pj) * ((1 - pj) / pj) = -1 := by field_simp [ne_of_gt hp0, ne_of_gt h1p]
          have h2 : (-pj / (1 - pj)) * ((1 - pj) / pj) ≤ tj * (1 / mv - 1) := by
            calc (-pj / (1 - pj)) * ((1 - pj) / pj)
                ≤ (-pj / (1 - pj)) * (1 / mv - 1) := by nlinarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr hp0) h1p]
              _ ≤ tj * (1 / mv - 1) := mul_le_mul_of_nonneg_right ht_lo h1m_nn
          linarith
      · rcases le_total 0 tj with ht | ht
        · have h1 : 1 + tj * (1 / mv - 1) ≤ 1 / mv := by nlinarith
          have h2 : 1 / mv ≤ 1 / pj := div_le_div_of_nonneg_left zero_le_one hp0 (le_of_lt hm_gt)
          exact le_trans (le_trans h1 h2) (le_max_left _ _)
        · have h1 : 1 + tj * (1 / mv - 1) ≤ 1 := by nlinarith
          linarith
    · rw [zero_div, zero_sub, mul_neg_one]
      have h1 : 1 - tj ≤ 1 / (1 - pj) := by
        have : 1 - (-pj / (1 - pj)) = 1 / (1 - pj) := by field_simp [ne_of_gt h1p]; ring
        linarith
      exact ⟨by linarith, le_trans h1 (le_max_right _ _)⟩
  have hνg_sum : ∑ y ∈ S, ν y * g y = 1 := by
    have hrew : ∀ y ∈ S, ν y * g y = (1 - tj) * ν y + (tj / mv) * (ν y * adjInd c j v y) := fun y _ => by
      dsimp [g]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hνsum]
    change (1 - tj) * 1 + (tj / mv) * mv = 1
    field_simp [ne_of_gt hmv_pos]; ring
  have hTne : T.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hzero : ∑ y ∈ S, ν y * g y = 0 := Finset.sum_eq_zero fun y hy => by
      have hle : g y ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hmem : y ∈ T := Finset.mem_filter.mpr ⟨hy, hpos⟩
        rw [hem] at hmem; exact Finset.notMem_empty y hmem
      rw [le_antisymm hle (hg_bd y hy).1, mul_zero]
    linarith
  refine ⟨hTne, hg_bd, hνg_sum, ?_⟩
  let lam : Fin N → ℝ := fun y => (ν y) ^ q / ∑ z ∈ S, (ν z) ^ q
  have hlam_den : 0 < ∑ z ∈ S, (ν z) ^ q :=
    lq_sum_pos hS (fun y hy => le_of_lt (hνpos y hy)) hνsum hqpos
  have hlam_sum : ∑ y ∈ S, lam y = 1 := by dsimp [lam]; rw [← Finset.sum_div, div_self (ne_of_gt hlam_den)]
  have hlam_pos : ∀ y ∈ S, 0 < lam y := fun y hy => div_pos (Real.rpow_pos_of_pos (hνpos y hy) q) hlam_den
  have hdiv_eq : (∑ y ∈ T, (ν y * g y) ^ q) / (∑ y ∈ S, (ν y) ^ q) = ∑ y ∈ S, lam y * (g y) ^ q := by
    have hfilt : ∑ y ∈ T, (ν y * g y) ^ q = ∑ y ∈ S, (ν y) ^ q * (g y) ^ q := by
      dsimp [T]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy => ?_
      split_ifs with hgp
      · exact Real.mul_rpow (le_of_lt (hνpos y hy)) (le_of_lt hgp)
      · push Not at hgp
        rw [le_antisymm hgp (hg_bd y hy).1, Real.zero_rpow (ne_of_gt hqpos), mul_zero]
    rw [hfilt, Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => by dsimp [lam]; ring
  rw [hdiv_eq]
  have hlam_g : ∑ y ∈ S, lam y * g y ≤ 1 + (Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hdiff : ∑ y ∈ S, lam y * g y - 1 = (tj / mv) * ((∑ y ∈ S, lam y * adjInd c j v y) - mv) := by
      have h1 : ∀ y ∈ S, lam y * g y = (1 - tj) * lam y + (tj / mv) * (lam y * adjInd c j v y) := fun y _ => by
        dsimp [g]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlam_sum]
      field_simp [ne_of_gt hmv_pos]; ring
    have htj_abs : |tj| ≤ Γ := by
      rw [abs_le]; constructor
      · have h1 : -Γ ≤ -pj / (1 - pj) := by
          have : pj / (1 - pj) ≤ 1 / (1 - pj) := div_le_div_of_nonneg_right (le_of_lt hp1) (le_of_lt h1p)
          have h2 : 1 / (1 - pj) ≤ Γ := le_max_right _ _
          have hnd : -pj / (1 - pj) = -(pj / (1 - pj)) := neg_div (1 - pj) pj
          linarith only [this, h2, hnd]
        linarith only [h1, ht_lo]
      · linarith
    have herr_div : |(∑ y ∈ S, lam y * adjInd c j v y) - mv| ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos hnpos] at hlam_err
      have h1 := div_le_div_of_nonneg_right hlam_err (le_of_lt hnpos)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hnpos)] at h1
      have hpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) / (n : ℝ) = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hnpos]; congr 1; norm_num
      linarith
    have hab : |∑ y ∈ S, lam y * g y - 1| ≤ (Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hdiff, abs_mul, abs_div, abs_of_pos hmv_pos]
      have hfrac : |tj| / mv ≤ Γ / pj :=
        div_le_div₀ (by linarith) htj_abs hp0 (le_of_lt hm_gt)
      exact mul_le_mul hfrac herr_div (abs_nonneg _) (by positivity)
    linarith [(abs_le.mp hab).2]
  have hν_ent : ∑ y ∈ S, ν y * (g y * Real.log (g y)) ≤ divK pj tj := by
    have hht : -pj ≤ (1 - pj) * tj := by
      have h1 := (div_le_iff₀ h1p).mp ht_lo; linarith only [h1]
    rcases eq_or_lt_of_le hmv_le1 with hmv1 | hmvlt1
    ·
      have hadj1 : ∀ y ∈ S, adjInd c j v y = 1 := fun y hy => by
        by_contra hne
        have h0 : adjInd c j v y = 0 := by unfold adjInd at hne ⊢; split_ifs at hne ⊢ <;> [exact absurd rfl hne; rfl]
        have hlt : ∑ z ∈ S, ν z * adjInd c j v z < ∑ z ∈ S, ν z := by
          refine Finset.sum_lt_sum (fun z hz => by unfold adjInd; split_ifs <;> linarith [hνpos z hz])
            ⟨y, hy, by rw [h0, mul_zero]; exact hνpos y hy⟩
        change mv < ∑ z ∈ S, ν z at hlt; rw [hmv1, hνsum] at hlt; exact lt_irrefl 1 hlt
      have hzero : ∑ y ∈ S, ν y * (g y * Real.log (g y)) = 0 := Finset.sum_eq_zero fun y hy => by
        have hg1 : g y = 1 := by dsimp [g]; rw [hadj1 y hy, hmv1]; ring
        rw [hg1, Real.log_one, mul_zero, mul_zero]
      rw [hzero]; exact divK_nonneg hp0 (le_of_lt hp1) hht ht_hi
    ·
      set S1 := S.filter fun y => y ≠ v ∧ c v y = j
      set S0 := S.filter fun y => ¬(y ≠ v ∧ c v y = j)
      have hS1_sum : ∑ y ∈ S1, ν y = mv := by
        dsimp [S1, mv, colMean, adjInd]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      have hS0_sum : ∑ y ∈ S0, ν y = 1 - mv := by
        have hpart := Finset.sum_filter_add_sum_filter_not S (fun y => y ≠ v ∧ c v y = j) ν
        dsimp [S0]; rw [hνsum] at hpart; dsimp [S1] at hS1_sum; linarith
      have hent_eq : ∑ y ∈ S, ν y * (g y * Real.log (g y)) = divK mv tj := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun y => y ≠ v ∧ c v y = j)]
        have h1 : ∑ y ∈ S1, ν y * (g y * Real.log (g y)) =
            mv * ((1 - tj + tj / mv) * Real.log (1 - tj + tj / mv)) := by
          have hpt : ∀ y ∈ S1, ν y * (g y * Real.log (g y)) = ν y * ((1 - tj + tj / mv) * Real.log (1 - tj + tj / mv)) := fun y hy => by
            have hc : y ≠ v ∧ c v y = j := (Finset.mem_filter.mp hy).2
            have hgy : g y = 1 - tj + tj / mv := by dsimp [g, adjInd]; rw [ite_eq_left hc]; ring
            rw [hgy]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hS1_sum]
        have h0 : ∑ y ∈ S0, ν y * (g y * Real.log (g y)) =
            (1 - mv) * ((1 - tj) * Real.log (1 - tj)) := by
          have hpt : ∀ y ∈ S0, ν y * (g y * Real.log (g y)) = ν y * ((1 - tj) * Real.log (1 - tj)) := fun y hy => by
            have hc : ¬(y ≠ v ∧ c v y = j) := (Finset.mem_filter.mp hy).2
            have hgy : g y = 1 - tj := by dsimp [g, adjInd]; rw [ite_eq_right hc]; ring
            rw [hgy]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hS0_sum]
        change (∑ y ∈ S1, ν y * (g y * Real.log (g y))) + (∑ y ∈ S0, ν y * (g y * Real.log (g y))) = divK mv tj
        rw [h1, h0, divK_def, ite_eq_right (ne_of_lt hmvlt1)]
        have hm_id : mv * (1 - tj + tj / mv) = mv + (1 - mv) * tj := by field_simp [ne_of_gt hmv_pos]; ring
        linear_combination Real.log (1 - tj + tj / mv) * hm_id
      rw [hent_eq]
      exact divK_antitone_p hp0 (le_of_lt hm_gt) hmv_le1 hht ht_hi
  have hxlog_bd : ∀ x : ℝ, 0 ≤ x → x ≤ Γ → |x * Real.log x| ≤ Mxl := fun x hx0 hxΓ => by
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · simp only [zero_mul, abs_zero]; exact le_trans (le_of_lt (Real.exp_pos _)) (le_max_left _ _)
    · rcases le_total x 1 with hx1 | hx1
      · have hneg : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
        rw [abs_of_nonpos hneg]
        have h1 : -Real.log x ≤ Real.exp (-Real.log x - 1) := by linarith [Real.add_one_le_exp (-Real.log x - 1)]
        have h2 : Real.exp (-Real.log x - 1) = Real.exp (-1) / x := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hxpos, div_eq_mul_inv, mul_comm]
        have h3 : -(x * Real.log x) ≤ Real.exp (-1) := by
          have := mul_le_mul_of_nonneg_left (h2 ▸ h1) hx0
          rw [mul_div_cancel₀ _ (ne_of_gt hxpos)] at this; linarith
        exact le_trans h3 (le_max_left _ _)
      · have hpos : 0 ≤ x * Real.log x := mul_nonneg hx0 (Real.log_nonneg hx1)
        rw [abs_of_nonneg hpos]
        have h1 : x * Real.log x ≤ Γ * Real.log Γ :=
          mul_le_mul hxΓ (Real.log_le_log hxpos hxΓ) (Real.log_nonneg hx1) (by linarith)
        exact le_trans h1 (le_max_right _ _)
  have hlam_ent : ∑ y ∈ S, lam y * (g y * Real.log (g y)) ≤ divK pj tj + Mxl * Ctv / (n : ℝ) := by
    have hdiff : ∑ y ∈ S, lam y * (g y * Real.log (g y)) - ∑ y ∈ S, ν y * (g y * Real.log (g y)) ≤ Mxl * Ctv / (n : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ y ∈ S, (lam y * (g y * Real.log (g y)) - ν y * (g y * Real.log (g y)))
          ≤ ∑ y ∈ S, |lam y - ν y| * Mxl := Finset.sum_le_sum fun y hy => by
              have hrew : lam y * (g y * Real.log (g y)) - ν y * (g y * Real.log (g y)) =
                  (lam y - ν y) * (g y * Real.log (g y)) := by ring
              rw [hrew]
              exact le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxlog_bd (g y) (hg_bd y hy).1 (hg_bd y hy).2) (abs_nonneg _))
        _ = (∑ y ∈ S, |lam y - ν y|) * Mxl := (Finset.sum_mul _ _ _).symm
        _ ≤ (Ctv / (n : ℝ)) * Mxl := mul_le_mul_of_nonneg_right htv (le_trans (le_of_lt (Real.exp_pos _)) (le_max_left _ _))
        _ = Mxl * Ctv / (n : ℝ) := by ring
    linarith
  have hsum_q : ∑ y ∈ S, lam y * (g y) ^ q ≤
      1 + (Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ)) + (q - 1) * (divK pj tj + Mxl * Ctv / (n : ℝ)) + (Λ / 2) * (q - 1) ^ 2 := by
    have hpt : ∀ y ∈ S, lam y * (g y) ^ q ≤
        lam y * g y + (q - 1) * (lam y * (g y * Real.log (g y))) + lam y * ((Λ / 2) * (q - 1) ^ 2) := fun y hy => by
      have h1 := rpow_sub_linear_le hq1 hq2 hΓ2 (hg_bd y hy).1 (hg_bd y hy).2
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (hlam_pos y hy))
      dsimp [Λ] at h2 ⊢; linarith
    calc ∑ y ∈ S, lam y * (g y) ^ q
        ≤ ∑ y ∈ S, (lam y * g y + (q - 1) * (lam y * (g y * Real.log (g y))) + lam y * ((Λ / 2) * (q - 1) ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = (∑ y ∈ S, lam y * g y) + (q - 1) * (∑ y ∈ S, lam y * (g y * Real.log (g y))) +
            (∑ y ∈ S, lam y) * ((Λ / 2) * (q - 1) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 1 + (Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ)) + (q - 1) * (divK pj tj + Mxl * Ctv / (n : ℝ)) +
            1 * ((Λ / 2) * (q - 1) ^ 2) := by
          rw [hlam_sum]
          have := mul_le_mul_of_nonneg_left hlam_ent (le_of_lt (sub_pos.mpr hq1))
          linarith
      _ = 1 + (Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ)) + (q - 1) * (divK pj tj + Mxl * Ctv / (n : ℝ)) +
            (Λ / 2) * (q - 1) ^ 2 := by ring
  have hsum_pos : 0 < ∑ y ∈ S, lam y * (g y) ^ q := by
    obtain ⟨y0, hy0⟩ := hTne
    have hy0S : y0 ∈ S := (Finset.mem_filter.mp hy0).1
    have hgy0 : 0 < g y0 := (Finset.mem_filter.mp hy0).2
    exact lt_of_lt_of_le (mul_pos (hlam_pos y0 hy0S) (Real.rpow_pos_of_pos hgy0 q))
      (Finset.single_le_sum (fun y hy => mul_nonneg (le_of_lt (hlam_pos y hy)) (Real.rpow_nonneg (hg_bd y hy).1 q)) hy0S)
  have hnq1 : ((n : ℝ) - Lj) * (q - 1) = Lj := by dsimp [q]; field_simp [ne_of_gt hnL]; ring
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have h1_le_sqrt : 1 ≤ Real.sqrt (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt this
  have h1_div_n_le : 1 / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
    rw [div_le_div_iff₀ hnpos hsqrt_pos]; nlinarith [Real.mul_self_sqrt (le_of_lt hnpos)]
  have hexp_arg : ((n : ℝ) - Lj) *
      ((Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ)) + (q - 1) * (divK pj tj + Mxl * Ctv / (n : ℝ)) + (Λ / 2) * (q - 1) ^ 2) ≤
      Lj * divK pj tj + (Γ / pj + Lj * Mxl * Ctv + Λ * Lj ^ 2) / Real.sqrt (n : ℝ) := by
    have hterm1 : ((n : ℝ) - Lj) * ((Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ (Γ / pj) / Real.sqrt (n : ℝ) := by
      have h1 : (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (le_of_lt hnpos),
          ← Real.rpow_one_add' (le_of_lt hnpos) (by norm_num)]; congr 1; norm_num
      have h2 : ((n : ℝ) - Lj) * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (le_of_lt hnpos) _)
      have h3 : (Γ / pj) * (((n : ℝ) - Lj) * (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ (Γ / pj) * (1 / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (h1 ▸ h2) (by positivity)
      have hL : ((n : ℝ) - Lj) * ((Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ))) = (Γ / pj) * (((n : ℝ) - Lj) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      have hR : (Γ / pj) * (1 / Real.sqrt (n : ℝ)) = (Γ / pj) / Real.sqrt (n : ℝ) := by ring
      linarith only [h3, hL, hR]
    have hterm2 : ((n : ℝ) - Lj) * ((q - 1) * (divK pj tj + Mxl * Ctv / (n : ℝ))) ≤
        Lj * divK pj tj + (Lj * Mxl * Ctv) / Real.sqrt (n : ℝ) := by
      have hrew : ((n : ℝ) - Lj) * ((q - 1) * (divK pj tj + Mxl * Ctv / (n : ℝ))) =
          Lj * divK pj tj + (Lj * Mxl * Ctv) * (1 / (n : ℝ)) := by
        linear_combination (divK pj tj + Mxl * Ctv / (n : ℝ)) * hnq1
      rw [hrew]
      have hMxl_nn : 0 ≤ Mxl := le_trans (le_of_lt (Real.exp_pos _)) (le_max_left _ _)
      have h1 := mul_le_mul_of_nonneg_left h1_div_n_le (show (0 : ℝ) ≤ Lj * Mxl * Ctv by positivity)
      have hR : (Lj * Mxl * Ctv) * (1 / Real.sqrt (n : ℝ)) = (Lj * Mxl * Ctv) / Real.sqrt (n : ℝ) := by ring
      linarith only [h1, hR]
    have hterm3 : ((n : ℝ) - Lj) * ((Λ / 2) * (q - 1) ^ 2) ≤ (Λ * Lj ^ 2) / Real.sqrt (n : ℝ) := by
      have hq1_le : q - 1 ≤ 2 * Lj / (n : ℝ) := by
        have hqeq : q - 1 = Lj / ((n : ℝ) - Lj) := by dsimp [q]; field_simp [ne_of_gt hnL]; ring
        have h2L : 2 * Lj ≤ (n : ℝ) := by
          have : (n : ℝ) / ((n : ℝ) - Lj) ≤ 2 := hq2
          rw [div_le_iff₀ hnL] at this; linarith only [this]
        rw [hqeq, div_le_div_iff₀ hnL hnpos]; nlinarith only [h2L, hL0]
      have hrew : ((n : ℝ) - Lj) * ((Λ / 2) * (q - 1) ^ 2) = (Λ / 2) * Lj * (q - 1) := by
        linear_combination (Λ / 2) * (q - 1) * hnq1
      rw [hrew]
      have hΛ_nn : 0 ≤ Λ := le_trans (by positivity) (le_max_left _ _)
      calc (Λ / 2) * Lj * (q - 1)
          ≤ (Λ / 2) * Lj * (2 * Lj / (n : ℝ)) := mul_le_mul_of_nonneg_left hq1_le (by positivity)
        _ = (Λ * Lj ^ 2) * (1 / (n : ℝ)) := by ring
        _ ≤ (Λ * Lj ^ 2) * (1 / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left h1_div_n_le (by positivity)
        _ = (Λ * Lj ^ 2) / Real.sqrt (n : ℝ) := by ring
    have hadd : (Γ / pj) / Real.sqrt (n : ℝ) + (Lj * Mxl * Ctv) / Real.sqrt (n : ℝ) + (Λ * Lj ^ 2) / Real.sqrt (n : ℝ) =
        (Γ / pj + Lj * Mxl * Ctv + Λ * Lj ^ 2) / Real.sqrt (n : ℝ) := by ring
    linarith only [hterm1, hterm2, hterm3, hadd]
  calc (∑ y ∈ S, lam y * (g y) ^ q) ^ ((n : ℝ) - Lj)
      ≤ (Real.exp ((Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ)) + (q - 1) * (divK pj tj + Mxl * Ctv / (n : ℝ)) +
          (Λ / 2) * (q - 1) ^ 2)) ^ ((n : ℝ) - Lj) := by
        refine Real.rpow_le_rpow (le_of_lt hsum_pos) ?_ (le_of_lt hnL)
        exact le_trans hsum_q (by linarith [Real.add_one_le_exp ((Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ)) +
          (q - 1) * (divK pj tj + Mxl * Ctv / (n : ℝ)) + (Λ / 2) * (q - 1) ^ 2)])
    _ = Real.exp (((n : ℝ) - Lj) * ((Γ / pj) * (n : ℝ) ^ (-(3 / 2 : ℝ)) +
          (q - 1) * (divK pj tj + Mxl * Ctv / (n : ℝ)) + (Λ / 2) * (q - 1) ^ 2)) := by
        rw [← Real.exp_mul]; congr 1; ring
    _ ≤ Real.exp (Lj * divK pj tj + (Γ / pj + Lj * Mxl * Ctv + Λ * Lj ^ 2) / Real.sqrt (n : ℝ)) :=
        Real.exp_le_exp.mpr hexp_arg

private lemma coord_moment_bound
    {G : Finset (Fin N)} {μ xj ρj : Fin N → ℝ} {c_aux Emax : ℝ} {k n : ℕ}
    (hc0 : 0 < c_aux) (hk1 : 1 ≤ k) (hnk : k ≤ n)
    (hμ_nn : ∀ i ∈ G, 0 ≤ μ i) (hρ : ∀ i ∈ G, 1 / 2 ≤ ρj i)
    (hplus : ∑ i ∈ G, μ i * (max 0 (1 + c_aux * xj i * ρj i / (n : ℝ))) ^ n ≤ Emax)
    (hminus : ∑ i ∈ G, μ i * (max 0 (1 + (-c_aux) * xj i * ρj i / (n : ℝ))) ^ n ≤ Emax) :
    ∑ i ∈ G, μ i * |xj i| ^ k ≤ (4 * (k : ℝ) / c_aux) ^ k * (2 * Emax) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set m : ℕ := n / k
  have hm1 : 1 ≤ m := Nat.div_pos hnk hk1
  have hmk_le : m * k ≤ n := Nat.div_mul_le_self n k
  have h2mk_ge : (n : ℝ) ≤ 2 * (m : ℝ) * (k : ℝ) := by
    have hlt : n < (m + 1) * k := by
      have := Nat.lt_div_mul_add (a := n) (b := k) (by omega)
      dsimp [m]; linarith
    have hm_le : m + 1 ≤ 2 * m := by omega
    have : n ≤ 2 * m * k := by nlinarith
    exact_mod_cast this
  have hpt : ∀ i ∈ G, (c_aux / (4 * (k : ℝ))) ^ k * |xj i| ^ k ≤
      (max 0 (1 + c_aux * xj i * ρj i / (n : ℝ))) ^ n +
      (max 0 (1 + (-c_aux) * xj i * ρj i / (n : ℝ))) ^ n := fun i hi => by
    have h1 : 1 + c_aux * |xj i| / (2 * (n : ℝ)) ≤
        max (max 0 (1 + c_aux * xj i * ρj i / (n : ℝ)))
            (max 0 (1 + (-c_aux) * xj i * ρj i / (n : ℝ))) := by
      rcases le_total 0 (xj i) with hx | hx
      · rw [abs_of_nonneg hx]
        have harg : 1 + c_aux * xj i / (2 * (n : ℝ)) ≤ 1 + c_aux * xj i * ρj i / (n : ℝ) := by
          have hcx : 0 ≤ c_aux * xj i := mul_nonneg (le_of_lt hc0) hx
          have h1 : c_aux * xj i / 2 ≤ c_aux * xj i * ρj i := by nlinarith only [hcx, hρ i hi]
          have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hnpos)
          rw [div_div] at h2; linarith only [h2]
        exact le_trans (le_trans harg (le_max_right 0 _)) (le_max_left _ _)
      · rw [abs_of_nonpos hx]
        have harg : 1 + c_aux * (-xj i) / (2 * (n : ℝ)) ≤ 1 + (-c_aux) * xj i * ρj i / (n : ℝ) := by
          have hcx : 0 ≤ c_aux * (-xj i) := mul_nonneg (le_of_lt hc0) (neg_nonneg.mpr hx)
          have h1 : c_aux * (-xj i) / 2 ≤ (-c_aux) * xj i * ρj i := by nlinarith only [hcx, hρ i hi]
          have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hnpos)
          rw [div_div] at h2; linarith only [h2]
        exact le_trans (le_trans harg (le_max_right 0 _)) (le_max_right _ _)
    set w : ℝ := c_aux * |xj i| / (2 * (n : ℝ))
    have hw0 : 0 ≤ w := by dsimp [w]; positivity
    have hpow_n : (1 + w) ^ n ≤
        (max 0 (1 + c_aux * xj i * ρj i / (n : ℝ))) ^ n +
        (max 0 (1 + (-c_aux) * xj i * ρj i / (n : ℝ))) ^ n := by
      have hmax_pow : (max (max 0 (1 + c_aux * xj i * ρj i / (n : ℝ)))
          (max 0 (1 + (-c_aux) * xj i * ρj i / (n : ℝ)))) ^ n ≤
          (max 0 (1 + c_aux * xj i * ρj i / (n : ℝ))) ^ n +
          (max 0 (1 + (-c_aux) * xj i * ρj i / (n : ℝ))) ^ n := by
        rcases le_total (max 0 (1 + c_aux * xj i * ρj i / (n : ℝ)))
            (max 0 (1 + (-c_aux) * xj i * ρj i / (n : ℝ))) with hm | hm
        · rw [max_eq_right hm]; linarith [pow_nonneg (le_max_left 0 (1 + c_aux * xj i * ρj i / (n : ℝ))) n]
        · rw [max_eq_left hm]; linarith [pow_nonneg (le_max_left 0 (1 + (-c_aux) * xj i * ρj i / (n : ℝ))) n]
      exact le_trans (pow_le_pow_left₀ (by linarith) h1 n) hmax_pow
    have hmw : (c_aux / (4 * (k : ℝ))) * |xj i| ≤ (m : ℝ) * w := by
      dsimp [w]
      have : c_aux * |xj i| * (n : ℝ) ≤ c_aux * |xj i| * (2 * (m : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left h2mk_ge (by positivity)
      rw [show (c_aux / (4 * (k : ℝ))) * |xj i| = c_aux * |xj i| / (4 * (k : ℝ)) by ring,
          show (m : ℝ) * (c_aux * |xj i| / (2 * (n : ℝ))) = (m : ℝ) * (c_aux * |xj i|) / (2 * (n : ℝ)) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hpow_k : (c_aux / (4 * (k : ℝ))) ^ k * |xj i| ^ k ≤ (1 + w) ^ n := by
      rw [← mul_pow]
      calc ((c_aux / (4 * (k : ℝ))) * |xj i|) ^ k
          ≤ (1 + (m : ℝ) * w) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ ((1 + w) ^ m) ^ k := pow_le_pow_left₀ (by positivity) (one_add_mul_le_pow (by linarith only [hw0]) m) k
        _ = (1 + w) ^ (m * k) := (pow_mul (1 + w) m k).symm
        _ ≤ (1 + w) ^ n := pow_le_pow_right₀ (by linarith) hmk_le
    exact le_trans hpow_k hpow_n
  have hsum : (c_aux / (4 * (k : ℝ))) ^ k * ∑ i ∈ G, μ i * |xj i| ^ k ≤ 2 * Emax := by
    calc (c_aux / (4 * (k : ℝ))) ^ k * ∑ i ∈ G, μ i * |xj i| ^ k
        = ∑ i ∈ G, μ i * ((c_aux / (4 * (k : ℝ))) ^ k * |xj i| ^ k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i ∈ G, μ i * ((max 0 (1 + c_aux * xj i * ρj i / (n : ℝ))) ^ n +
            (max 0 (1 + (-c_aux) * xj i * ρj i / (n : ℝ))) ^ n) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hμ_nn i hi)
      _ = (∑ i ∈ G, μ i * (max 0 (1 + c_aux * xj i * ρj i / (n : ℝ))) ^ n) +
          (∑ i ∈ G, μ i * (max 0 (1 + (-c_aux) * xj i * ρj i / (n : ℝ))) ^ n) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Emax + Emax := add_le_add hplus hminus
      _ = 2 * Emax := by ring
  have hinv_pos : 0 < (4 * (k : ℝ) / c_aux) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hinv_pos)
  have hcancel : (4 * (k : ℝ) / c_aux) ^ k * (c_aux / (4 * (k : ℝ))) ^ k = 1 := by
    rw [← mul_pow, show (4 * (k : ℝ) / c_aux) * (c_aux / (4 * (k : ℝ))) = 1 by
      field_simp [ne_of_gt hc0, ne_of_gt hkpos], one_pow]
  rw [← mul_assoc, hcancel, one_mul] at hmul; exact hmul

end MultiWalkCore


private lemma max_zero_div_of_pos {a z : ℝ} (hz : 0 < z) :
    max 0 (a / z) = max 0 a / z := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_right (div_nonneg ha (le_of_lt hz)), max_eq_right ha]
  · push Not at ha
    rw [max_eq_left (le_of_lt (div_neg_of_neg_of_pos ha hz)), max_eq_left (le_of_lt ha), zero_div]

private lemma tilt_col_norm_bound_eval {N : ℕ} (c : Fin N → Fin N → Fin 3) (n : ℕ)
    {S : Finset (Fin N)} {ν : Fin N → ℝ} {pj Lj : ℝ} {j : Fin 3} {v : Fin N} {tj : ℝ}
    {Ctv Ctil : ℝ}
    (hS : S.Nonempty) (hp0 : 0 < pj) (hp1 : pj < 1) (hL0 : 0 < Lj) (hn2L : 2 * Lj ≤ (n : ℝ)) (hn3 : 3 ≤ n)
    (hνpos : ∀ y ∈ S, 0 < ν y) (hνsum : ∑ y ∈ S, ν y = 1)
    (hm_gt : pj < colMean c j S ν v)
    (ht_lo : -pj / (1 - pj) ≤ tj) (ht_hi : tj ≤ 1) (hCtv_nn : 0 ≤ Ctv)
    (hCtil_eq : Ctil = max (1 / pj) (1 / (1 - pj)) / pj +
      Lj * max (Real.exp (-1)) (max (1 / pj) (1 / (1 - pj)) * Real.log (max (1 / pj) (1 / (1 - pj)))) * Ctv +
      max (4 * Real.exp (-2)) ((max (1 / pj) (1 / (1 - pj))) ^ 2 * (Real.log (max (1 / pj) (1 / (1 - pj)))) ^ 2) * Lj ^ 2)
    (htv : ∑ y ∈ S, |(ν y) ^ ((n : ℝ) / ((n : ℝ) - Lj)) / (∑ z ∈ S, (ν z) ^ ((n : ℝ) / ((n : ℝ) - Lj))) - ν y| ≤ Ctv / (n : ℝ))
    (hlam_err : |(n : ℝ) * ((∑ y ∈ S, ((ν y) ^ ((n : ℝ) / ((n : ℝ) - Lj)) /
        (∑ z ∈ S, (ν z) ^ ((n : ℝ) / ((n : ℝ) - Lj)))) * adjInd c j v y) - colMean c j S ν v)| ≤
        (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    let g : Fin N → ℝ := fun y => 1 + tj * (adjInd c j v y / colMean c j S ν v - 1)
    let T := S.filter fun y => 0 < g y
    T.Nonempty ∧
    (∀ y ∈ S, 0 ≤ g y) ∧
    ((∑ y ∈ T, (ν y * g y) ^ ((n : ℝ) / ((n : ℝ) - Lj))) / (∑ y ∈ S, (ν y) ^ ((n : ℝ) / ((n : ℝ) - Lj)))) ^ ((n : ℝ) - Lj) ≤
      Real.exp (Lj * divK pj tj + Ctil / Real.sqrt (n : ℝ)) := by
  subst hCtil_eq
  have htb := tilt_col_norm_bound (Ctv := Ctv) c n hS hp0 hp1 hL0 hn2L hn3 hνpos hνsum hm_gt ht_lo ht_hi hCtv_nn htv hlam_err
  exact ⟨htb.1, fun y hy => (htb.2.1 y hy).1, htb.2.2.2⟩

private lemma multi_walk_diag_bound {N : ℕ} (I : Finset (Fin 3))
    (n dP : ℕ) (AP C gap E_aux M_diag : ℝ) (M_mom : ℕ → ℝ)
    (hn16 : 16 ≤ n) (hn2dP : 2 * dP ≤ n)
    (hgap : 0 < gap) (_hAP_nn : 0 ≤ AP)
    (hE_aux_pos : 0 < E_aux) (hE_aux_ge1 : 1 ≤ E_aux)
    (hM_mom_nn : ∀ k, 0 ≤ M_mom k) (hM_mom0 : M_mom 0 = 2 * E_aux)
    (hMdiag_eq : M_diag = Real.sqrt (2 * AP ^ 2 * (1 + (I.card : ℝ) * ∑ _j ∈ I, M_mom (2 * dP))))
    (hthr_d : 8 * M_diag / gap + 4 < (n : ℝ))
    (G : Finset (Fin N)) (μ : Fin N → ℝ) (x_mat : Fin 3 → Fin N → Fin N → ℝ) (P : (Fin 3 → ℝ) → ℝ)
    (hμ_nn : ∀ i ∈ G, 0 ≤ μ i) (hμG_le1 : ∑ i ∈ G, μ i ≤ 1)
    (hμ_atom : ∀ i ∈ G, μ i ≤ (1 / 4 : ℝ) ^ n)
    (hP_bd : ∀ x : Fin 3 → ℝ, |C + P x| ≤ AP * (1 + ∑ j ∈ I, |x j| ^ dP))
    (hmom : ∀ (k : ℕ), 1 ≤ k → k ≤ n → ∀ v ∈ G, ∀ j ∈ I,
      ∑ i ∈ G, μ i * |x_mat j v i| ^ k ≤ M_mom k) :
    ∑ v ∈ G, μ v * μ v * |C + P (fun j => x_mat j v v)| ≤ gap / 8 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcs : (∑ v ∈ G, μ v * μ v * |C + P (fun j => x_mat j v v)|) ^ 2 ≤
      (∑ v ∈ G, μ v * μ v) * (∑ v ∈ G, μ v * μ v * (C + P (fun j => x_mat j v v)) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq G
      (fun v => Real.sqrt (μ v * μ v))
      (fun v => Real.sqrt (μ v * μ v) * |C + P (fun j => x_mat j v v)|)
    have hlhs : ∑ v ∈ G, Real.sqrt (μ v * μ v) * (Real.sqrt (μ v * μ v) * |C + P (fun j => x_mat j v v)|) =
        ∑ v ∈ G, μ v * μ v * |C + P (fun j => x_mat j v v)| := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (hμ_nn v hv) (hμ_nn v hv))]
    have hrhs1 : ∑ v ∈ G, (Real.sqrt (μ v * μ v)) ^ 2 = ∑ v ∈ G, μ v * μ v :=
      Finset.sum_congr rfl fun v hv => Real.sq_sqrt (mul_nonneg (hμ_nn v hv) (hμ_nn v hv))
    have hrhs2 : ∑ v ∈ G, (Real.sqrt (μ v * μ v) * |C + P (fun j => x_mat j v v)|) ^ 2 =
        ∑ v ∈ G, μ v * μ v * (C + P (fun j => x_mat j v v)) ^ 2 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hμ_nn v hv) (hμ_nn v hv)), sq_abs]
    rw [hlhs, hrhs1, hrhs2] at h1; exact h1
  have hμ2_le : ∑ v ∈ G, μ v * μ v ≤ (1 / 4 : ℝ) ^ n := by
    calc ∑ v ∈ G, μ v * μ v ≤ ∑ v ∈ G, μ v * (1 / 4 : ℝ) ^ n :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hμ_atom v hv) (hμ_nn v hv)
      _ = (∑ v ∈ G, μ v) * (1 / 4 : ℝ) ^ n := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right hμG_le1 (by positivity)
      _ = (1 / 4 : ℝ) ^ n := one_mul _
  have hdiag_mom : ∑ v ∈ G, μ v * μ v * (C + P (fun j => x_mat j v v)) ^ 2 ≤
      2 * AP ^ 2 * (1 + (I.card : ℝ) * ∑ _j ∈ I, M_mom (2 * dP)) := by
    have hsub_GG : ∑ v ∈ G, μ v * μ v * (C + P (fun j => x_mat j v v)) ^ 2 ≤
        ∑ v ∈ G, ∑ i ∈ G, μ v * μ i * (C + P (fun j => x_mat j v i)) ^ 2 :=
      Finset.sum_le_sum fun v hv => Finset.single_le_sum
        (f := fun i => μ v * μ i * (C + P (fun j => x_mat j v i)) ^ 2)
        (fun i hi => mul_nonneg (mul_nonneg (hμ_nn v hv) (hμ_nn i hi)) (sq_nonneg _)) hv
    have hsq_pt : ∀ v ∈ G, ∀ i ∈ G, (C + P (fun j => x_mat j v i)) ^ 2 ≤
        2 * AP ^ 2 * (1 + (I.card : ℝ) * ∑ j ∈ I, |x_mat j v i| ^ (2 * dP)) := fun v _ i _ => by
      have h1 := hP_bd (fun j => x_mat j v i)
      have hsq1 : (C + P (fun j => x_mat j v i)) ^ 2 ≤ AP ^ 2 * (1 + ∑ j ∈ I, |x_mat j v i| ^ dP) ^ 2 := by
        rw [← sq_abs (C + P (fun j => x_mat j v i)), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsq2 : (1 + ∑ j ∈ I, |x_mat j v i| ^ dP) ^ 2 ≤ 2 * (1 + (∑ j ∈ I, |x_mat j v i| ^ dP) ^ 2) := by
        nlinarith [sq_nonneg (1 - ∑ j ∈ I, |x_mat j v i| ^ dP)]
      have hcsI : (∑ j ∈ I, |x_mat j v i| ^ dP) ^ 2 ≤ (I.card : ℝ) * ∑ j ∈ I, |x_mat j v i| ^ (2 * dP) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun j => |x_mat j v i| ^ dP)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
        refine le_trans h (le_of_eq ?_)
        congr 1; refine Finset.sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm dP 2]
      nlinarith only [hsq1, hsq2, hcsI, sq_nonneg AP]
    have hμG_nn : 0 ≤ ∑ v ∈ G, μ v := Finset.sum_nonneg fun v hv => hμ_nn v hv
    calc ∑ v ∈ G, μ v * μ v * (C + P (fun j => x_mat j v v)) ^ 2
        ≤ ∑ v ∈ G, ∑ i ∈ G, μ v * μ i * (2 * AP ^ 2 * (1 + (I.card : ℝ) * ∑ j ∈ I, |x_mat j v i| ^ (2 * dP))) :=
          le_trans hsub_GG (Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hsq_pt v hv i hi) (mul_nonneg (hμ_nn v hv) (hμ_nn i hi)))
      _ = 2 * AP ^ 2 * ((∑ v ∈ G, μ v) ^ 2 + (I.card : ℝ) * ∑ v ∈ G, μ v * ∑ j ∈ I, ∑ i ∈ G, μ i * |x_mat j v i| ^ (2 * dP)) := by
          have hsq_μ : (∑ v ∈ G, μ v) ^ 2 = ∑ v ∈ G, ∑ i ∈ G, μ v * μ i := by
            rw [sq, Finset.sum_mul_sum]
          have hswap : ∀ v ∈ G, ∑ j ∈ I, ∑ i ∈ G, μ i * |x_mat j v i| ^ (2 * dP) =
              ∑ i ∈ G, ∑ j ∈ I, μ i * |x_mat j v i| ^ (2 * dP) := fun _ _ => Finset.sum_comm
          rw [hsq_μ, mul_add, ← mul_assoc (2 * AP ^ 2) (I.card : ℝ), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [hswap v hv, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mul_add, mul_one, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * AP ^ 2 * (1 + (I.card : ℝ) * ∑ _j ∈ I, M_mom (2 * dP)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsq1 : (∑ v ∈ G, μ v) ^ 2 ≤ 1 := by nlinarith only [hμG_le1, hμG_nn]
          have hmom2 : ∑ v ∈ G, μ v * ∑ j ∈ I, ∑ i ∈ G, μ i * |x_mat j v i| ^ (2 * dP) ≤ ∑ _j ∈ I, M_mom (2 * dP) := by
            by_cases hd0_p : dP = 0
            · subst hd0_p; simp only [mul_zero, pow_zero, mul_one, hM_mom0]
              calc ∑ v ∈ G, μ v * ∑ _j ∈ I, ∑ i ∈ G, μ i
                  ≤ ∑ v ∈ G, μ v * ∑ _j ∈ I, (2 * E_aux) := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun _ _ => by linarith) (hμ_nn v hv)
                _ = (∑ v ∈ G, μ v) * ∑ _j ∈ I, (2 * E_aux) := (Finset.sum_mul _ _ _).symm
                _ ≤ 1 * ∑ _j ∈ I, (2 * E_aux) := mul_le_mul_of_nonneg_right hμG_le1 (Finset.sum_nonneg fun _ _ => by linarith)
                _ = ∑ _j ∈ I, (2 * E_aux) := one_mul _
            · have h2dP1 : 1 ≤ 2 * dP := by omega
              calc ∑ v ∈ G, μ v * ∑ j ∈ I, ∑ i ∈ G, μ i * |x_mat j v i| ^ (2 * dP)
                  ≤ ∑ v ∈ G, μ v * ∑ _j ∈ I, M_mom (2 * dP) :=
                    Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum fun j hj => hmom (2 * dP) h2dP1 hn2dP v hv j hj) (hμ_nn v hv)
                _ = (∑ v ∈ G, μ v) * ∑ _j ∈ I, M_mom (2 * dP) := (Finset.sum_mul _ _ _).symm
                _ ≤ 1 * ∑ _j ∈ I, M_mom (2 * dP) := mul_le_mul_of_nonneg_right hμG_le1 (Finset.sum_nonneg fun _ _ => hM_mom_nn (2 * dP))
                _ = ∑ _j ∈ I, M_mom (2 * dP) := one_mul _
          nlinarith only [hsq1, hmom2, show (0 : ℝ) ≤ (I.card : ℝ) by positivity]
  have hMdiag_nn : 0 ≤ M_diag := by rw [hMdiag_eq]; exact Real.sqrt_nonneg _
  have hsq_tot : (∑ v ∈ G, μ v * μ v * |C + P (fun j => x_mat j v v)|) ^ 2 ≤ ((1 / 2 : ℝ) ^ n * M_diag) ^ 2 := by
    have hM_nn : 0 ≤ 2 * AP ^ 2 * (1 + (I.card : ℝ) * ∑ _j ∈ I, M_mom (2 * dP)) := by
      have : 0 ≤ ∑ _j ∈ I, M_mom (2 * dP) := Finset.sum_nonneg fun _ _ => hM_mom_nn (2 * dP)
      positivity
    rw [mul_pow, ← pow_mul, show ((1 / 2 : ℝ) ^ (n * 2)) = (1 / 4 : ℝ) ^ n by rw [mul_comm, pow_mul]; norm_num,
      hMdiag_eq, Real.sq_sqrt hM_nn]
    exact le_trans hcs (mul_le_mul hμ2_le hdiag_mom (Finset.sum_nonneg fun v hv => mul_nonneg (mul_nonneg (hμ_nn v hv) (hμ_nn v hv)) (sq_nonneg _)) (by positivity))
  have hsqrt_diag : ∑ v ∈ G, μ v * μ v * |C + P (fun j => x_mat j v v)| ≤ (1 / 2 : ℝ) ^ n * M_diag := by
    have h1 := Real.sqrt_le_sqrt hsq_tot
    rw [Real.sqrt_sq (Finset.sum_nonneg fun v hv => mul_nonneg (mul_nonneg (hμ_nn v hv) (hμ_nn v hv)) (abs_nonneg _)),
      Real.sqrt_sq (mul_nonneg (by positivity) hMdiag_nn)] at h1
    exact h1
  have h2n_ge : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ (1 : ℝ)) n
    norm_num at h1; linarith
  have hinv2 : (1 / 2 : ℝ) ^ n ≤ 1 / (n : ℝ) := by
    rw [one_div, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le hnpos h2n_ge
  have hfin_d : (1 / (n : ℝ)) * M_diag ≤ gap / 8 := by
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hnpos (by norm_num : (0 : ℝ) < 8)]
    have hlt8 : 8 * M_diag / gap < (n : ℝ) := by linarith only [hthr_d]
    have hmul := (div_lt_iff₀ hgap).mp hlt8; linarith only [hmul]
  exact le_trans hsqrt_diag (le_trans (mul_le_mul_of_nonneg_right hinv2 hMdiag_nn) hfin_d)

private lemma multi_walk_step4_contra {N : ℕ} (c : Fin N → Fin N → Fin 3)
    (I : Finset (Fin 3)) (hI : I.Nonempty)
    (p L u : Fin 3 → ℝ) (n : ℕ) (dP : ℕ) (AP : ℝ)
    (hn16 : 16 ≤ n) (hndP1 : dP + 1 ≤ n) (hn2dP : 2 * dP ≤ n)
    {na : Fin 3 → ℕ} {wa : (a : Fin 3) → Fin (na a) → ℝ} {ta : (a : Fin 3) → Fin (na a) → Fin 3 → ℝ}
    {nb : ℕ} {wb : Fin nb → ℝ} {tb : Fin nb → Fin 3 → ℝ}
    (hwa : ∀ a k, 0 ≤ wa a k) (hwb : ∀ k, 0 ≤ wb k)
    (hta_box : ∀ a k, ∀ j ∈ I, -p j / (1 - p j) ≤ ta a k j ∧ ta a k j ≤ 1)
    (hta_act : ∀ a ∈ I, ∀ k, ta a k a = 1)
    (htb_box : ∀ k, ∀ j ∈ I, -p j / (1 - p j) ≤ tb k j ∧ tb k j ≤ 1)
    (C RL gap Ctil_sum Cbad T E_aux CP_tail M_diag M_tilt W_tot : ℝ) (M_mom : ℕ → ℝ)
    (hRL_nn : 0 ≤ RL) (hCpos : 0 < C) (hgap_eq : gap = C - RL) (hgap : 0 < gap) (hAP_nn : 0 ≤ AP)
    (hCtil_nn : 0 ≤ Ctil_sum) (hCtil_le1 : Ctil_sum / Real.sqrt (n : ℝ) ≤ 1)
    (hCbad_nn : 0 ≤ Cbad) (hT1 : 1 ≤ T) (hTpos : 0 < T) (htail_bd : 4 * CP_tail / T ≤ gap / 8)
    (hE_aux_pos : 0 < E_aux) (hE_aux_ge1 : 1 ≤ E_aux) (hMtilt_ge1 : 1 ≤ M_tilt) (hWtot_pos : 0 < W_tot)
    (hM_mom_nn : ∀ k, 0 ≤ M_mom k) (hM_mom0 : M_mom 0 = 2 * E_aux)
    (hCP_eq : CP_tail = AP * (1 + ∑ _j ∈ I, (M_mom 1 + M_mom (dP + 1))))
    (hMdiag_eq : M_diag = Real.sqrt (2 * AP ^ 2 * (1 + (I.card : ℝ) * ∑ _j ∈ I, M_mom (2 * dP))))
    (hRL_eq : RL = (∑ a : Fin 3, ∑ k : Fin (na a), wa a k * Real.exp ((∑ j ∈ I, L j * divK (p j) (ta a k j)) - u a)) +
      (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, L j * divK (p j) (tb k j))))
    (hMtilt_eq : M_tilt = 1 + (∑ a : Fin 3, ∑ k : Fin (na a), ∑ j ∈ I, |ta a k j|) +
      (∑ k : Fin nb, ∑ j ∈ I, |tb k j|))
    (hWtot_eq : W_tot = 1 + (∑ a : Fin 3, ∑ k : Fin (na a), wa a k) + (∑ k : Fin nb, wb k))
    (hthr_rl : ((16 * (RL + 1) * (Ctil_sum + 1) * Real.exp 1) / gap) ^ 2 < (n : ℝ))
    (hthr_bad : ((16 * C * (Cbad + 1)) / gap) ^ 2 < (n : ℝ))
    (hthr_d : 8 * M_diag / gap + 4 < (n : ℝ))
    (hn_4MT : 4 * M_tilt * T + 4 < (n : ℝ))
    (hthr_exp : ((64 * W_tot * Real.exp (3 * M_tilt * T + 1) * (3 * M_tilt * T + 12 * M_tilt ^ 2 * T ^ 2)) / gap) ^ 4 < (n : ℝ))
    (G : Finset (Fin N)) (μ : Fin N → ℝ) (x_mat : Fin 3 → Fin N → Fin N → ℝ) (ρ_c : Fin 3 → Fin N → ℝ)
    (P : (Fin 3 → ℝ) → ℝ)
    (hμ_nn : ∀ i ∈ G, 0 ≤ μ i) (hμG_le1 : ∑ i ∈ G, μ i ≤ 1)
    (hμG_ge : 1 - Cbad / Real.sqrt (n : ℝ) ≤ ∑ i ∈ G, μ i)
    (hμ_atom : ∀ i ∈ G, μ i ≤ (1 / 4 : ℝ) ^ n)
    (hρ_err : ∀ i ∈ G, ∀ j ∈ I, |ρ_c j i - 1| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)))
    (hP_gram : 0 ≤ ∑ v ∈ G, ∑ i ∈ G, μ v * μ i * P (fun j => x_mat j v i))
    (hP_bd : ∀ x : Fin 3 → ℝ, |C + P x| ≤ AP * (1 + ∑ j ∈ I, |x j| ^ dP))
    (hpt : ∀ a : Fin 3, ∀ x : Fin 3 → ℝ,
      C + P x ≤ (∑ k : Fin (na a), wa a k * Real.exp (∑ j ∈ I, ta a k j * x j)) +
                (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, tb k j * x j)))
    (htilt_unrest : ∀ v ∈ G, ∀ t : Fin 3 → ℝ, (∀ j ∈ I, -p j / (1 - p j) ≤ t j ∧ t j ≤ 1) →
      ∑ i ∈ G, μ i * (∏ j ∈ I, (max 0 (1 + t j * x_mat j v i * ρ_c j i / (n : ℝ))) ^ n) ≤
        Real.exp ((∑ j ∈ I, L j * divK (p j) (t j)) + Ctil_sum / Real.sqrt (n : ℝ)))
    (htilt_resp : ∀ v ∈ G, ∀ a : Fin 3, ∀ t : Fin 3 → ℝ,
      (∀ j ∈ I, -p j / (1 - p j) ≤ t j ∧ t j ≤ 1) → (a ∈ I → t a = 1) →
      ∑ i ∈ colorNbhd c G a v, μ i * (∏ j ∈ I, (max 0 (1 + t j * x_mat j v i * ρ_c j i / (n : ℝ))) ^ n) ≤
        Real.exp ((∑ j ∈ I, L j * divK (p j) (t j)) - u a + Ctil_sum / Real.sqrt (n : ℝ)))
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ v ∈ G, ∀ j ∈ I, ∑ i ∈ G, μ i * |x_mat j v i| ^ k ≤ M_mom k) :
    False := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  let H_kern : (Fin 3 → ℝ) → Fin N → Fin N → ℝ := fun t v i =>
    ∏ j ∈ I, (max 0 (1 + t j * x_mat j v i * ρ_c j i / (n : ℝ))) ^ n
  let Sn : ℝ := ∑ v ∈ G, μ v *
    ((∑ a : Fin 3, ∑ k : Fin (na a), wa a k * ∑ i ∈ colorNbhd c G a v, μ i * H_kern (ta a k) v i) +
     (∑ k : Fin nb, wb k * ∑ i ∈ G, μ i * H_kern (tb k) v i))
  have hSn_ub : Sn ≤ RL + gap / 8 := by
    have hinner : ∀ v ∈ G,
        (∑ a : Fin 3, ∑ k : Fin (na a), wa a k * ∑ i ∈ colorNbhd c G a v, μ i * H_kern (ta a k) v i) +
        (∑ k : Fin nb, wb k * ∑ i ∈ G, μ i * H_kern (tb k) v i) ≤
        RL * Real.exp (Ctil_sum / Real.sqrt (n : ℝ)) := fun v hv => by
      have h1 : ∑ a : Fin 3, ∑ k : Fin (na a), wa a k * ∑ i ∈ colorNbhd c G a v, μ i * H_kern (ta a k) v i ≤
          (∑ a : Fin 3, ∑ k : Fin (na a), wa a k * Real.exp ((∑ j ∈ I, L j * divK (p j) (ta a k j)) - u a)) *
            Real.exp (Ctil_sum / Real.sqrt (n : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => ?_
        have hr := htilt_resp v hv a (ta a k) (hta_box a k) (fun haI => hta_act a haI k)
        rw [Real.exp_add] at hr
        have := mul_le_mul_of_nonneg_left hr (hwa a k); linarith
      have h2 : ∑ k : Fin nb, wb k * ∑ i ∈ G, μ i * H_kern (tb k) v i ≤
          (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, L j * divK (p j) (tb k j))) *
            Real.exp (Ctil_sum / Real.sqrt (n : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => ?_
        have hr := htilt_unrest v hv (tb k) (htb_box k)
        rw [Real.exp_add] at hr
        have := mul_le_mul_of_nonneg_left hr (hwb k); linarith
      rw [hRL_eq]; linarith
    have hSn1 : Sn ≤ RL * Real.exp (Ctil_sum / Real.sqrt (n : ℝ)) := by
      calc Sn ≤ ∑ v ∈ G, μ v * (RL * Real.exp (Ctil_sum / Real.sqrt (n : ℝ))) :=
            Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hinner v hv) (hμ_nn v hv)
        _ = (∑ v ∈ G, μ v) * (RL * Real.exp (Ctil_sum / Real.sqrt (n : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (RL * Real.exp (Ctil_sum / Real.sqrt (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hμG_le1 (mul_nonneg hRL_nn (le_of_lt (Real.exp_pos _)))
        _ = RL * Real.exp (Ctil_sum / Real.sqrt (n : ℝ)) := one_mul _
    have hexp_diff : RL * (Real.exp (Ctil_sum / Real.sqrt (n : ℝ)) - 1) ≤ gap / 8 := by
      have he1 : Real.exp (Ctil_sum / Real.sqrt (n : ℝ)) - 1 ≤ (Ctil_sum / Real.sqrt (n : ℝ)) * Real.exp 1 := by
        have ha := abs_exp_sub_one_le (Ctil_sum / Real.sqrt (n : ℝ))
        rw [abs_of_nonneg (div_nonneg hCtil_nn (le_of_lt hsqrt_pos)),
          abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (div_nonneg hCtil_nn (le_of_lt hsqrt_pos))))] at ha
        exact le_trans ha (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hCtil_le1) (div_nonneg hCtil_nn (le_of_lt hsqrt_pos)))
      have hsq := Real.sqrt_lt_sqrt (by positivity) hthr_rl
      rw [Real.sqrt_sq (by positivity)] at hsq
      have hstep : RL * ((Ctil_sum / Real.sqrt (n : ℝ)) * Real.exp 1) ≤ gap / 8 := by
        have h1 : RL * Ctil_sum * Real.exp 1 ≤ (RL + 1) * (Ctil_sum + 1) * Real.exp 1 := by
          have : RL * Ctil_sum ≤ (RL + 1) * (Ctil_sum + 1) := by nlinarith
          exact mul_le_mul_of_nonneg_right this (le_of_lt (Real.exp_pos 1))
        have h2 : (RL + 1) * (Ctil_sum + 1) * Real.exp 1 / Real.sqrt (n : ℝ) ≤ gap / 16 := by
          rw [div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 16)]
          have := (div_lt_iff₀ hgap).mp hsq; linarith
        calc RL * ((Ctil_sum / Real.sqrt (n : ℝ)) * Real.exp 1)
            = (RL * Ctil_sum * Real.exp 1) / Real.sqrt (n : ℝ) := by ring
          _ ≤ ((RL + 1) * (Ctil_sum + 1) * Real.exp 1) / Real.sqrt (n : ℝ) :=
              div_le_div_of_nonneg_right h1 (le_of_lt hsqrt_pos)
          _ ≤ gap / 16 := h2
          _ ≤ gap / 8 := by linarith
      have hRL_e : RL * Real.exp (Ctil_sum / Real.sqrt (n : ℝ)) - RL = RL * (Real.exp (Ctil_sum / Real.sqrt (n : ℝ)) - 1) := by ring
      have hm := mul_le_mul_of_nonneg_left he1 hRL_nn
      linarith only [hm, hstep]
    linarith only [hSn1, hexp_diff]
  set GG : Finset (Fin N × Fin N) := G ×ˢ G
  set BT : Finset (Fin N × Fin N) := GG.filter fun q => ∀ j ∈ I, |x_mat j q.1 q.2| ≤ T
  set BT_off : Finset (Fin N × Fin N) := BT.filter fun q => q.1 ≠ q.2
  have hIcard3 : (I.card : ℝ) ≤ 3 := by
    have : I.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ I)
    simp only [Finset.card_univ, Fintype.card_fin] at this; exact_mod_cast this
  have hH_approx : ∀ (q : Fin N × Fin N), q ∈ BT_off → ∀ (t : Fin 3 → ℝ),
      (∀ j ∈ I, |t j| ≤ M_tilt) →
      Real.exp (∑ j ∈ I, t j * x_mat j q.1 q.2) - gap / (8 * W_tot) ≤ H_kern t q.1 q.2 := by
    intro q hq t htM
    have hqBT : q ∈ BT := (Finset.mem_filter.mp hq).1
    have hqGG : q ∈ GG := (Finset.mem_filter.mp hqBT).1
    have hiG : q.2 ∈ G := (Finset.mem_product.mp hqGG).2
    have hxT : ∀ j ∈ I, |x_mat j q.1 q.2| ≤ T := (Finset.mem_filter.mp hqBT).2
    have h14 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 16) h16 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      have h16eq : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show (4 : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
      linarith
    have hlog_err : ∀ j ∈ I,
        |t j * x_mat j q.1 q.2 * ρ_c j q.2 - t j * x_mat j q.1 q.2| ≤ M_tilt * T * (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧
        |t j * x_mat j q.1 q.2 * ρ_c j q.2 / (n : ℝ)| ≤ 1 / 2 := fun j hj => by
      have hρ_e : |ρ_c j q.2 - 1| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := hρ_err q.2 hiG j hj
      have hρ_abs : |ρ_c j q.2| ≤ 3 / 2 := by
        have := abs_le.mp hρ_e; rw [abs_le]; constructor <;> linarith
      constructor
      · rw [show t j * x_mat j q.1 q.2 * ρ_c j q.2 - t j * x_mat j q.1 q.2 = t j * x_mat j q.1 q.2 * (ρ_c j q.2 - 1) by ring,
          abs_mul, abs_mul]
        have h1 : |t j| * |x_mat j q.1 q.2| ≤ M_tilt * T := mul_le_mul (htM j hj) (hxT j hj) (abs_nonneg _) (by linarith)
        exact mul_le_mul h1 hρ_e (abs_nonneg _) (by positivity)
      · rw [abs_div, abs_of_pos hnpos, abs_mul, abs_mul]
        have h1 : |t j| * |x_mat j q.1 q.2| * |ρ_c j q.2| ≤ M_tilt * T * (3 / 2) :=
          mul_le_mul (mul_le_mul (htM j hj) (hxT j hj) (abs_nonneg _) (by linarith)) hρ_abs (abs_nonneg _) (by positivity)
        rw [div_le_div_iff₀ hnpos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hH_pos_eq : H_kern t q.1 q.2 = Real.exp (∑ j ∈ I, (n : ℝ) * Real.log (1 + t j * x_mat j q.1 q.2 * ρ_c j q.2 / (n : ℝ))) := by
      dsimp [H_kern]; rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hu12 := (hlog_err j hj).2
      have h1pos : 0 < 1 + t j * x_mat j q.1 q.2 * ρ_c j q.2 / (n : ℝ) := by linarith [(abs_le.mp hu12).1]
      rw [max_eq_right (le_of_lt h1pos), Real.exp_nat_mul, Real.exp_log h1pos]
    rw [hH_pos_eq]
    set E_log : ℝ := (3 * M_tilt * T + 12 * M_tilt ^ 2 * T ^ 2) * (n : ℝ) ^ (-(1 / 4 : ℝ))
    have hdiff_log : |(∑ j ∈ I, (n : ℝ) * Real.log (1 + t j * x_mat j q.1 q.2 * ρ_c j q.2 / (n : ℝ))) -
        (∑ j ∈ I, t j * x_mat j q.1 q.2)| ≤ E_log := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ j ∈ I, ((n : ℝ) * Real.log (1 + t j * x_mat j q.1 q.2 * ρ_c j q.2 / (n : ℝ)) - t j * x_mat j q.1 q.2)|
          ≤ ∑ j ∈ I, |(n : ℝ) * Real.log (1 + t j * x_mat j q.1 q.2 * ρ_c j q.2 / (n : ℝ)) - t j * x_mat j q.1 q.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ I, (M_tilt * T + 4 * M_tilt ^ 2 * T ^ 2) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := Finset.sum_le_sum fun j hj => by
            set u_ij : ℝ := t j * x_mat j q.1 q.2 * ρ_c j q.2 / (n : ℝ)
            have hu_le : |u_ij| ≤ 2 * M_tilt * T / (n : ℝ) := by
              dsimp [u_ij]; rw [abs_div, abs_of_pos hnpos, abs_mul, abs_mul]
              have hρ_abs : |ρ_c j q.2| ≤ 2 := by
                have := abs_le.mp (hρ_err q.2 hiG j hj); rw [abs_le]; constructor <;> linarith
              have h1 := mul_le_mul (mul_le_mul (htM j hj) (hxT j hj) (abs_nonneg _) (by linarith)) hρ_abs (abs_nonneg _) (by positivity)
              exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hnpos)
            have hquad := log_one_add_quad_err (hlog_err j hj).2
            have hsplit : (n : ℝ) * Real.log (1 + u_ij) - t j * x_mat j q.1 q.2 =
                (n : ℝ) * (Real.log (1 + u_ij) - u_ij) + (t j * x_mat j q.1 q.2 * ρ_c j q.2 - t j * x_mat j q.1 q.2) := by
              dsimp [u_ij]; field_simp [ne_of_gt hnpos]; ring
            rw [hsplit]
            have h1 : |(n : ℝ) * (Real.log (1 + u_ij) - u_ij)| ≤ 4 * M_tilt ^ 2 * T ^ 2 / (n : ℝ) := by
              rw [abs_mul, abs_of_pos hnpos]
              have hsq : u_ij ^ 2 ≤ (2 * M_tilt * T / (n : ℝ)) ^ 2 := by
                rw [← sq_abs u_ij]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
              calc (n : ℝ) * |Real.log (1 + u_ij) - u_ij| ≤ (n : ℝ) * u_ij ^ 2 := mul_le_mul_of_nonneg_left hquad (le_of_lt hnpos)
                _ ≤ (n : ℝ) * (2 * M_tilt * T / (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_of_lt hnpos)
                _ = 4 * M_tilt ^ 2 * T ^ 2 / (n : ℝ) := by field_simp [ne_of_gt hnpos]; ring
            have hinv_le : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [one_div, ← Real.rpow_neg_one]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
            have h1' : 4 * M_tilt ^ 2 * T ^ 2 / (n : ℝ) ≤ 4 * M_tilt ^ 2 * T ^ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
            have h2 := (hlog_err j hj).1
            linarith [abs_add_le ((n : ℝ) * (Real.log (1 + u_ij) - u_ij)) (t j * x_mat j q.1 q.2 * ρ_c j q.2 - t j * x_mat j q.1 q.2)]
        _ = (I.card : ℝ) * ((M_tilt * T + 4 * M_tilt ^ 2 * T ^ 2) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by simp
        _ ≤ 3 * ((M_tilt * T + 4 * M_tilt ^ 2 * T ^ 2) * (n : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_right hIcard3 (by positivity)
        _ = E_log := by dsimp [E_log]; ring
    have hElog_bd : Real.exp (3 * M_tilt * T + 1) * E_log ≤ gap / (8 * W_tot) := by
      set B4 : ℝ := (64 * W_tot * Real.exp (3 * M_tilt * T + 1) * (3 * M_tilt * T + 12 * M_tilt ^ 2 * T ^ 2)) / gap
      have hB4_pos : 0 < B4 := by dsimp [B4]; positivity
      have h1 : B4 < (n : ℝ) ^ (1 / 4 : ℝ) := by
        have := Real.rpow_lt_rpow (le_of_lt (pow_pos hB4_pos 4)) hthr_exp (by norm_num : (0 : ℝ) < 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hB4_pos), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at this
        exact this
      have h2 : (n : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / B4 := by
        rw [Real.rpow_neg (le_of_lt hnpos), ← one_div]
        exact one_div_lt_one_div_of_lt hB4_pos h1
      have hmul := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < Real.exp (3 * M_tilt * T + 1) * (3 * M_tilt * T + 12 * M_tilt ^ 2 * T ^ 2) by positivity)
      have hsimp : Real.exp (3 * M_tilt * T + 1) * (3 * M_tilt * T + 12 * M_tilt ^ 2 * T ^ 2) * (1 / B4) = gap / (64 * W_tot) := by
        dsimp [B4]; field_simp [ne_of_gt hgap, ne_of_gt hWtot_pos, ne_of_gt (Real.exp_pos (3 * M_tilt * T + 1)),
          ne_of_gt (show (0 : ℝ) < 3 * M_tilt * T + 12 * M_tilt ^ 2 * T ^ 2 by positivity)]
      have h64_le8 : gap / (64 * W_tot) ≤ gap / (8 * W_tot) :=
        div_le_div_of_nonneg_left (le_of_lt hgap) (by positivity) (by linarith only [hWtot_pos])
      have hassoc : Real.exp (3 * M_tilt * T + 1) * E_log =
          Real.exp (3 * M_tilt * T + 1) * (3 * M_tilt * T + 12 * M_tilt ^ 2 * T ^ 2) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        dsimp [E_log]; ring
      linarith only [hmul, hsimp, h64_le8, hassoc]
    have hsum_tx_le : ∑ j ∈ I, t j * x_mat j q.1 q.2 ≤ 3 * M_tilt * T := by
      calc ∑ j ∈ I, t j * x_mat j q.1 q.2 ≤ ∑ j ∈ I, |t j * x_mat j q.1 q.2| := Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ _j ∈ I, M_tilt * T := Finset.sum_le_sum fun j hj => by
            rw [abs_mul]; exact mul_le_mul (htM j hj) (hxT j hj) (abs_nonneg _) (by linarith)
        _ = (I.card : ℝ) * (M_tilt * T) := by simp
        _ ≤ 3 * (M_tilt * T) := mul_le_mul_of_nonneg_right hIcard3 (by positivity)
        _ = 3 * M_tilt * T := by ring
    have hexp_A_le : Real.exp (∑ j ∈ I, t j * x_mat j q.1 q.2) ≤ Real.exp (3 * M_tilt * T + 1) :=
      Real.exp_le_exp.mpr (by linarith only [hsum_tx_le])
    have h1_sub : 1 - E_log ≤ Real.exp (-E_log) := by linarith only [Real.add_one_le_exp (-E_log)]
    have hlow_exp : Real.exp ((∑ j ∈ I, t j * x_mat j q.1 q.2) - E_log) ≤
        Real.exp (∑ j ∈ I, (n : ℝ) * Real.log (1 + t j * x_mat j q.1 q.2 * ρ_c j q.2 / (n : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hdiff_log).1])
    have hprod : Real.exp (∑ j ∈ I, t j * x_mat j q.1 q.2) - Real.exp (∑ j ∈ I, t j * x_mat j q.1 q.2) * E_log ≤
        Real.exp ((∑ j ∈ I, t j * x_mat j q.1 q.2) - E_log) := by
      rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
      have hm := mul_le_mul_of_nonneg_left h1_sub (le_of_lt (Real.exp_pos (∑ j ∈ I, t j * x_mat j q.1 q.2)))
      linarith only [hm]
    have hE_nn : 0 ≤ E_log := by
      dsimp [E_log]
      exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hMtilt_ge1])) (le_of_lt hTpos))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M_tilt)) (sq_nonneg T))) (Real.rpow_nonneg (le_of_lt hnpos) _)
    have herr_le : Real.exp (∑ j ∈ I, t j * x_mat j q.1 q.2) * E_log ≤ gap / (8 * W_tot) :=
      le_trans (mul_le_mul_of_nonneg_right hexp_A_le hE_nn) hElog_bd
    linarith only [hlow_exp, hprod, herr_le]
  have hSn_BT : ∑ q ∈ BT_off, μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2)) - gap / 8 ≤ Sn := by
    have hSn_eq : Sn = ∑ q ∈ GG, μ q.1 * μ q.2 *
        ((if q.1 ≠ q.2 then ∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k * H_kern (ta (c q.1 q.2) k) q.1 q.2 else 0) +
         (∑ k : Fin nb, wb k * H_kern (tb k) q.1 q.2)) := by
      dsimp [Sn, GG]; rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ a : Fin 3, μ v * ∑ k : Fin (na a), wa a k * ∑ i ∈ colorNbhd c G a v, μ i * H_kern (ta a k) v i =
          ∑ i ∈ G, μ v * μ i * (if v ≠ i then ∑ k : Fin (na (c v i)), wa (c v i) k * H_kern (ta (c v i) k) v i else 0) := by
        have hstep : ∀ a : Fin 3, μ v * ∑ k : Fin (na a), wa a k * ∑ i ∈ colorNbhd c G a v, μ i * H_kern (ta a k) v i =
            ∑ i ∈ G, if i ≠ v ∧ c v i = a then μ v * μ i * ∑ k : Fin (na a), wa a k * H_kern (ta a k) v i else 0 := fun a => by
          rw [Finset.mul_sum]
          trans ∑ k : Fin (na a), ∑ i ∈ G, if i ≠ v ∧ c v i = a then μ v * μ i * (wa a k * H_kern (ta a k) v i) else 0
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [← mul_assoc, Finset.mul_sum, colorNbhd, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs
            · rw [Finset.mul_sum]
            · simp
        rw [Finset.sum_congr rfl fun a _ => hstep a, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hvi : v = i
        · subst hvi; simp
        · rw [ite_eq_left hvi, Finset.sum_eq_single (c v i)]
          · simp [Ne.symm hvi]
          · intro a _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h2 : ∑ k : Fin nb, μ v * (wb k * ∑ i ∈ G, μ i * H_kern (tb k) v i) =
          ∑ i ∈ G, μ v * μ i * ∑ k : Fin nb, wb k * H_kern (tb k) v i := by
        trans ∑ k : Fin nb, ∑ i ∈ G, μ v * μ i * (wb k * H_kern (tb k) v i)
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hSn_eq]
    have hdrop : ∑ q ∈ BT_off, μ q.1 * μ q.2 *
        ((∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k * H_kern (ta (c q.1 q.2) k) q.1 q.2) +
         (∑ k : Fin nb, wb k * H_kern (tb k) q.1 q.2)) ≤
        ∑ q ∈ GG, μ q.1 * μ q.2 *
          ((if q.1 ≠ q.2 then ∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k * H_kern (ta (c q.1 q.2) k) q.1 q.2 else 0) +
           (∑ k : Fin nb, wb k * H_kern (tb k) q.1 q.2)) := by
      have hsub : BT_off ⊆ GG := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      refine le_trans (Finset.sum_le_sum fun q hq => by rw [ite_eq_left (Finset.mem_filter.mp hq).2])
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_)
      have h1 := hμ_nn q.1 (Finset.mem_product.mp hq).1
      have h2 := hμ_nn q.2 (Finset.mem_product.mp hq).2
      have hH_nn : ∀ t, 0 ≤ H_kern t q.1 q.2 := fun t => Finset.prod_nonneg fun _ _ => pow_nonneg (le_max_left _ _) n
      have hs1 : 0 ≤ (if q.1 ≠ q.2 then ∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k * H_kern (ta (c q.1 q.2) k) q.1 q.2 else 0) := by
        split_ifs
        · exact Finset.sum_nonneg fun k _ => mul_nonneg (hwa _ k) (hH_nn _)
        · exact le_refl 0
      have hs2 : 0 ≤ ∑ k : Fin nb, wb k * H_kern (tb k) q.1 q.2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hwb k) (hH_nn _)
      exact mul_nonneg (mul_nonneg h1 h2) (add_nonneg hs1 hs2)
    have hpt_BT : ∀ q ∈ BT_off, (C + P (fun j => x_mat j q.1 q.2)) - gap / 8 ≤
        (∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k * H_kern (ta (c q.1 q.2) k) q.1 q.2) +
        (∑ k : Fin nb, wb k * H_kern (tb k) q.1 q.2) := fun q hq => by
      have htaM : ∀ k : Fin (na (c q.1 q.2)), ∀ j ∈ I, |ta (c q.1 q.2) k j| ≤ M_tilt := fun k j hj => by
        rw [hMtilt_eq]
        have h1 : |ta (c q.1 q.2) k j| ≤ ∑ m ∈ I, |ta (c q.1 q.2) k m| :=
          Finset.single_le_sum (f := fun m => |ta (c q.1 q.2) k m|) (fun _ _ => abs_nonneg _) hj
        have h2 : ∑ m ∈ I, |ta (c q.1 q.2) k m| ≤ ∑ l : Fin (na (c q.1 q.2)), ∑ m ∈ I, |ta (c q.1 q.2) l m| :=
          Finset.single_le_sum (f := fun l : Fin (na (c q.1 q.2)) => ∑ m ∈ I, |ta (c q.1 q.2) l m|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        have h3 : ∑ l : Fin (na (c q.1 q.2)), ∑ m ∈ I, |ta (c q.1 q.2) l m| ≤
            ∑ a : Fin 3, ∑ l : Fin (na a), ∑ m ∈ I, |ta a l m| :=
          Finset.single_le_sum (f := fun a : Fin 3 => ∑ l : Fin (na a), ∑ m ∈ I, |ta a l m|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
        have h4 : 0 ≤ ∑ l : Fin nb, ∑ m ∈ I, |tb l m| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith only [h1, h2, h3, h4]
      have htbM : ∀ k : Fin nb, ∀ j ∈ I, |tb k j| ≤ M_tilt := fun k j hj => by
        rw [hMtilt_eq]
        have h1 : |tb k j| ≤ ∑ m ∈ I, |tb k m| := Finset.single_le_sum (f := fun m => |tb k m|) (fun _ _ => abs_nonneg _) hj
        have h2 : ∑ m ∈ I, |tb k m| ≤ ∑ l : Fin nb, ∑ m ∈ I, |tb l m| :=
          Finset.single_le_sum (f := fun l : Fin nb => ∑ m ∈ I, |tb l m|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        have h3 : 0 ≤ ∑ a : Fin 3, ∑ l : Fin (na a), ∑ m ∈ I, |ta a l m| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith only [h1, h2, h3]
      have hs1 : ∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k * Real.exp (∑ j ∈ I, ta (c q.1 q.2) k j * x_mat j q.1 q.2) -
          (∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k) * (gap / (8 * W_tot)) ≤
          ∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k * H_kern (ta (c q.1 q.2) k) q.1 q.2 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hmul := mul_le_mul_of_nonneg_left (hH_approx q hq (ta (c q.1 q.2) k) (htaM k)) (hwa _ k); linarith only [hmul]
      have hs2 : ∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, tb k j * x_mat j q.1 q.2) -
          (∑ k : Fin nb, wb k) * (gap / (8 * W_tot)) ≤
          ∑ k : Fin nb, wb k * H_kern (tb k) q.1 q.2 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hmul := mul_le_mul_of_nonneg_left (hH_approx q hq (tb k) (htbM k)) (hwb k); linarith only [hmul]
      have hwsum : (∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k) + (∑ k : Fin nb, wb k) ≤ W_tot := by
        rw [hWtot_eq]
        have h1 : ∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k ≤ ∑ a : Fin 3, ∑ k : Fin (na a), wa a k :=
          Finset.single_le_sum (f := fun a => ∑ k : Fin (na a), wa a k) (fun a _ => Finset.sum_nonneg fun k _ => hwa a k) (Finset.mem_univ _)
        linarith only [h1]
      have htot_err : ((∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k) + (∑ k : Fin nb, wb k)) * (gap / (8 * W_tot)) ≤ gap / 8 := by
        calc ((∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k) + (∑ k : Fin nb, wb k)) * (gap / (8 * W_tot))
            ≤ W_tot * (gap / (8 * W_tot)) := mul_le_mul_of_nonneg_right hwsum (by positivity)
          _ = gap / 8 := by field_simp [ne_of_gt hWtot_pos]
      have hptq := hpt (c q.1 q.2) (fun j => x_mat j q.1 q.2)
      linarith only [hs1, hs2, htot_err, hptq]
    have hμ_BT_le1 : ∑ q ∈ BT_off, μ q.1 * μ q.2 ≤ 1 := by
      have hsub : BT_off ⊆ GG := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc ∑ q ∈ BT_off, μ q.1 * μ q.2
          ≤ ∑ q ∈ GG, μ q.1 * μ q.2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
              mul_nonneg (hμ_nn q.1 (Finset.mem_product.mp hq).1) (hμ_nn q.2 (Finset.mem_product.mp hq).2)
        _ = (∑ v ∈ G, μ v) * (∑ i ∈ G, μ i) := by dsimp [GG]; rw [Finset.sum_product, ← Finset.sum_mul_sum]
        _ ≤ 1 * 1 := by
            have hG0 : 0 ≤ ∑ v ∈ G, μ v := Finset.sum_nonneg fun v hv => hμ_nn v hv
            exact mul_le_mul hμG_le1 hμG_le1 hG0 zero_le_one
        _ = 1 := one_mul 1
    calc ∑ q ∈ BT_off, μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2)) - gap / 8
        ≤ ∑ q ∈ BT_off, μ q.1 * μ q.2 * ((C + P (fun j => x_mat j q.1 q.2)) - gap / 8) := by
          have h1 : ∑ q ∈ BT_off, μ q.1 * μ q.2 * ((C + P (fun j => x_mat j q.1 q.2)) - gap / 8) =
              (∑ q ∈ BT_off, μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2))) - (∑ q ∈ BT_off, μ q.1 * μ q.2) * (gap / 8) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [h1]; have hm := mul_le_mul_of_nonneg_right hμ_BT_le1 (by linarith only [hgap] : 0 ≤ gap / 8); linarith only [hm]
      _ ≤ ∑ q ∈ BT_off, μ q.1 * μ q.2 *
            ((∑ k : Fin (na (c q.1 q.2)), wa (c q.1 q.2) k * H_kern (ta (c q.1 q.2) k) q.1 q.2) +
             (∑ k : Fin nb, wb k * H_kern (tb k) q.1 q.2)) :=
          Finset.sum_le_sum fun q hq => by
            have hqGG : q ∈ GG := (Finset.filter_subset _ _ ((Finset.filter_subset _ _) hq))
            exact mul_le_mul_of_nonneg_left (hpt_BT q hq)
              (mul_nonneg (hμ_nn q.1 (Finset.mem_product.mp hqGG).1) (hμ_nn q.2 (Finset.mem_product.mp hqGG).2))
      _ ≤ _ := hdrop
  have hGram_GG : C - gap / 8 ≤ ∑ q ∈ GG, μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2)) := by
    have hGG_eq : ∑ q ∈ GG, μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2)) =
        C * (∑ v ∈ G, μ v) ^ 2 + ∑ v ∈ G, ∑ i ∈ G, μ v * μ i * P (fun j => x_mat j v i) := by
      dsimp [GG]; rw [Finset.sum_product, sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hGG_eq]
    have hsq := Real.sqrt_lt_sqrt (by positivity) hthr_bad
    rw [Real.sqrt_sq (by positivity)] at hsq
    have herr_bad : 2 * C * (Cbad / Real.sqrt (n : ℝ)) ≤ gap / 8 := by
      have h1 : Cbad / Real.sqrt (n : ℝ) ≤ (Cbad + 1) / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right (by linarith) (le_of_lt hsqrt_pos)
      have h2 : 16 * C * (Cbad + 1) < Real.sqrt (n : ℝ) * gap := (div_lt_iff₀ hgap).mp hsq
      have h3 := div_le_div_of_nonneg_right (le_of_lt h2) (le_of_lt hsqrt_pos)
      rw [mul_comm (Real.sqrt (n : ℝ)) gap, mul_div_cancel_right₀ gap (ne_of_gt hsqrt_pos)] at h3
      have h4 : 2 * C * ((Cbad + 1) / Real.sqrt (n : ℝ)) ≤ gap / 8 := by
        have hrew : 16 * C * (Cbad + 1) / Real.sqrt (n : ℝ) = 8 * (2 * C * ((Cbad + 1) / Real.sqrt (n : ℝ))) := by ring
        linarith only [h3, hrew]
      nlinarith only [hCpos, h1, h4]
    have hμG_sq : 1 - 2 * (Cbad / Real.sqrt (n : ℝ)) ≤ (∑ v ∈ G, μ v) ^ 2 := by
      have h1 : 0 ≤ (1 - ∑ v ∈ G, μ v) ^ 2 := sq_nonneg _
      nlinarith only [h1, hμG_ge]
    nlinarith only [hCpos, hP_gram, hμG_sq, herr_bad]
  have hTail_le : ∑ q ∈ GG.filter (fun q => ¬∀ j ∈ I, |x_mat j q.1 q.2| ≤ T),
      μ q.1 * μ q.2 * |C + P (fun j => x_mat j q.1 q.2)| ≤ gap / 8 := by
    have hpt_tail : ∀ q ∈ GG.filter (fun q => ¬∀ j ∈ I, |x_mat j q.1 q.2| ≤ T),
        |C + P (fun j => x_mat j q.1 q.2)| ≤ (4 * AP / T) * ∑ j ∈ I, |x_mat j q.1 q.2| ^ (dP + 1) := fun q hq => by
      have hnot := (Finset.mem_filter.mp hq).2
      push Not at hnot; obtain ⟨j0, hj0, hgtT⟩ := hnot
      set Mq : ℝ := I.sup' hI fun j => |x_mat j q.1 q.2|
      have hMq_gt : T < Mq := lt_of_lt_of_le hgtT (Finset.le_sup' (fun j => |x_mat j q.1 q.2|) hj0)
      have hMq_ge1 : 1 ≤ Mq := le_trans hT1 (le_of_lt hMq_gt)
      have hMq_pos : 0 < Mq := lt_of_lt_of_le one_pos hMq_ge1
      have hMq_pow_le : Mq ^ (dP + 1) ≤ ∑ j ∈ I, |x_mat j q.1 q.2| ^ (dP + 1) := by
        obtain ⟨jm, hjm, hMq_eq⟩ := Finset.exists_mem_eq_sup' hI (fun j => |x_mat j q.1 q.2|)
        rw [show Mq = |x_mat jm q.1 q.2| from hMq_eq]
        exact Finset.single_le_sum (f := fun j => |x_mat j q.1 q.2| ^ (dP + 1)) (fun _ _ => pow_nonneg (abs_nonneg _) _) hjm
      have hsum_dP : 1 + ∑ j ∈ I, |x_mat j q.1 q.2| ^ dP ≤ 4 * Mq ^ dP := by
        have h1 : (1 : ℝ) ≤ Mq ^ dP := one_le_pow₀ hMq_ge1
        have h2 : ∑ j ∈ I, |x_mat j q.1 q.2| ^ dP ≤ (I.card : ℝ) * Mq ^ dP := by
          calc ∑ j ∈ I, |x_mat j q.1 q.2| ^ dP ≤ ∑ _j ∈ I, Mq ^ dP :=
                Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (abs_nonneg _) (Finset.le_sup' (fun m => |x_mat m q.1 q.2|) hj) dP
            _ = (I.card : ℝ) * Mq ^ dP := by simp
        nlinarith only [h1, h2, hIcard3, pow_nonneg (le_of_lt hMq_pos) dP]
      have hMq_step : Mq ^ dP ≤ (1 / T) * Mq ^ (dP + 1) := by
        rw [pow_succ', one_div, inv_mul_eq_div, le_div_iff₀ hTpos, mul_comm (Mq ^ dP) T]
        exact mul_le_mul_of_nonneg_right (le_of_lt hMq_gt) (pow_nonneg (le_of_lt hMq_pos) dP)
      have hP := hP_bd (fun j => x_mat j q.1 q.2)
      calc |C + P (fun j => x_mat j q.1 q.2)|
          ≤ AP * (1 + ∑ j ∈ I, |x_mat j q.1 q.2| ^ dP) := hP
        _ ≤ AP * (4 * Mq ^ dP) := mul_le_mul_of_nonneg_left hsum_dP hAP_nn
        _ ≤ AP * (4 * ((1 / T) * Mq ^ (dP + 1))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMq_step (by norm_num)) hAP_nn
        _ = (4 * AP / T) * Mq ^ (dP + 1) := by ring
        _ ≤ (4 * AP / T) * ∑ j ∈ I, |x_mat j q.1 q.2| ^ (dP + 1) := mul_le_mul_of_nonneg_left hMq_pow_le (by positivity)
    calc ∑ q ∈ GG.filter (fun q => ¬∀ j ∈ I, |x_mat j q.1 q.2| ≤ T), μ q.1 * μ q.2 * |C + P (fun j => x_mat j q.1 q.2)|
        ≤ ∑ q ∈ GG.filter (fun q => ¬∀ j ∈ I, |x_mat j q.1 q.2| ≤ T),
            μ q.1 * μ q.2 * ((4 * AP / T) * ∑ j ∈ I, |x_mat j q.1 q.2| ^ (dP + 1)) :=
          Finset.sum_le_sum fun q hq => by
            have hqGG := (Finset.mem_filter.mp hq).1
            exact mul_le_mul_of_nonneg_left (hpt_tail q hq)
              (mul_nonneg (hμ_nn q.1 (Finset.mem_product.mp hqGG).1) (hμ_nn q.2 (Finset.mem_product.mp hqGG).2))
      _ ≤ ∑ q ∈ GG, μ q.1 * μ q.2 * ((4 * AP / T) * ∑ j ∈ I, |x_mat j q.1 q.2| ^ (dP + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ =>
            mul_nonneg (mul_nonneg (hμ_nn q.1 (Finset.mem_product.mp hq).1) (hμ_nn q.2 (Finset.mem_product.mp hq).2))
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _))
      _ = (4 * AP / T) * ∑ v ∈ G, μ v * ∑ j ∈ I, ∑ i ∈ G, μ i * |x_mat j v i| ^ (dP + 1) := by
          dsimp [GG]; rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm (s := I) (t := G), Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (4 * AP / T) * ∑ v ∈ G, μ v * ∑ _j ∈ I, M_mom (dP + 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j hj => hmom (dP + 1) (by omega) hndP1 v hv j hj) (hμ_nn v hv)) (by positivity)
      _ = (4 * AP / T) * ((∑ v ∈ G, μ v) * ∑ _j ∈ I, M_mom (dP + 1)) := by rw [← Finset.sum_mul]
      _ ≤ (4 * AP / T) * (1 * ∑ _j ∈ I, M_mom (dP + 1)) := by
          have hM_nn : 0 ≤ ∑ _j ∈ I, M_mom (dP + 1) := Finset.sum_nonneg fun _ _ => hM_mom_nn (dP + 1)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμG_le1 hM_nn) (by positivity)
      _ ≤ 4 * CP_tail / T := by
          rw [one_mul, hCP_eq]
          have hsum_le : ∑ _j ∈ I, M_mom (dP + 1) ≤ 1 + ∑ _j ∈ I, (M_mom 1 + M_mom (dP + 1)) := by
            have h1 : ∑ _j ∈ I, M_mom (dP + 1) ≤ ∑ _j ∈ I, (M_mom 1 + M_mom (dP + 1)) :=
              Finset.sum_le_sum fun _ _ => by linarith [hM_mom_nn 1]
            linarith
          have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 4 * AP / T by positivity)
          have hrew : 4 * AP / T * (1 + ∑ _j ∈ I, (M_mom 1 + M_mom (dP + 1))) = 4 * (AP * (1 + ∑ _j ∈ I, (M_mom 1 + M_mom (dP + 1)))) / T := by ring
          linarith only [hmul, hrew]
      _ ≤ gap / 8 := htail_bd
  have hDiag_le : ∑ v ∈ G, μ v * μ v * |C + P (fun j => x_mat j v v)| ≤ gap / 8 :=
    multi_walk_diag_bound I n dP AP C gap E_aux M_diag M_mom hn16 hn2dP hgap hAP_nn
      hE_aux_pos hE_aux_ge1 hM_mom_nn hM_mom0 hMdiag_eq hthr_d G μ x_mat P
      hμ_nn hμG_le1 hμ_atom hP_bd hmom
  have hsplit_GG : ∑ q ∈ GG, μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2)) ≤
      (∑ q ∈ BT_off, μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2))) +
      (∑ q ∈ GG.filter (fun q => ¬∀ j ∈ I, |x_mat j q.1 q.2| ≤ T), μ q.1 * μ q.2 * |C + P (fun j => x_mat j q.1 q.2)|) +
      (∑ v ∈ G, μ v * μ v * |C + P (fun j => x_mat j v v)|) := by
    have h1 := Finset.sum_filter_add_sum_filter_not GG (fun q => ∀ j ∈ I, |x_mat j q.1 q.2| ≤ T)
      (fun q => μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2)))
    have h2 := Finset.sum_filter_add_sum_filter_not BT (fun q => q.1 ≠ q.2)
      (fun q => μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2)))
    have htail_abs : ∑ q ∈ GG.filter (fun q => ¬∀ j ∈ I, |x_mat j q.1 q.2| ≤ T),
        μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2)) ≤
        ∑ q ∈ GG.filter (fun q => ¬∀ j ∈ I, |x_mat j q.1 q.2| ≤ T),
        μ q.1 * μ q.2 * |C + P (fun j => x_mat j q.1 q.2)| :=
      Finset.sum_le_sum fun q hq => by
        have hqGG := (Finset.mem_filter.mp hq).1
        exact mul_le_mul_of_nonneg_left (le_abs_self _)
          (mul_nonneg (hμ_nn q.1 (Finset.mem_product.mp hqGG).1) (hμ_nn q.2 (Finset.mem_product.mp hqGG).2))
    have hdiag_abs : ∑ q ∈ BT.filter (fun q => ¬q.1 ≠ q.2),
        μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2)) ≤
        ∑ v ∈ G, μ v * μ v * |C + P (fun j => x_mat j v v)| := by
      have hsub : BT.filter (fun q => ¬q.1 ≠ q.2) ⊆ G.image (fun v => (v, v)) := by
        intro q hq
        have hqGG : q ∈ GG := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have heq : q.1 = q.2 := not_not.mp (Finset.mem_filter.mp hq).2
        exact Finset.mem_image.mpr ⟨q.1, (Finset.mem_product.mp hqGG).1, Prod.ext rfl heq⟩
      calc ∑ q ∈ BT.filter (fun q => ¬q.1 ≠ q.2), μ q.1 * μ q.2 * (C + P (fun j => x_mat j q.1 q.2))
          ≤ ∑ q ∈ BT.filter (fun q => ¬q.1 ≠ q.2), μ q.1 * μ q.2 * |C + P (fun j => x_mat j q.1 q.2)| :=
            Finset.sum_le_sum fun q hq => by
              have hqGG := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
              exact mul_le_mul_of_nonneg_left (le_abs_self _)
                (mul_nonneg (hμ_nn q.1 (Finset.mem_product.mp hqGG).1) (hμ_nn q.2 (Finset.mem_product.mp hqGG).2))
        _ ≤ ∑ q ∈ G.image (fun v => (v, v)), μ q.1 * μ q.2 * |C + P (fun j => x_mat j q.1 q.2)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
              exact mul_nonneg (mul_nonneg (hμ_nn v hv) (hμ_nn v hv)) (abs_nonneg _)
        _ = ∑ v ∈ G, μ v * μ v * |C + P (fun j => x_mat j v v)| := by
            rw [Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).1]
    dsimp [BT, BT_off] at h1 h2 hdiag_abs ⊢
    linarith only [h1, h2, htail_abs, hdiag_abs]
  linarith only [hSn_ub, hSn_BT, hGram_GG, hTail_le, hDiag_le, hsplit_GG, hgap_eq, hgap]

private lemma multi_walk_tilt_and_moments
    {N : ℕ} (c : Fin N → Fin N → Fin 3) (I : Finset (Fin 3))
    (p L u : Fin 3 → ℝ) (η : ℝ) (n : ℕ)
    (hp0 : ∀ j ∈ I, 0 < p j) (hp1 : ∀ j ∈ I, p j < 1) (hL0 : ∀ j ∈ I, 0 < L j)
    (hLn : ∀ j ∈ I, 0 < L j ∧ L j < (n : ℝ)) (hη : 0 < η)
    (hn16 : 16 ≤ n) (hn3 : 3 ≤ n) (hn_2L2 : ∀ j ∈ I, 2 * L j + 2 < (n : ℝ))
    {W X0 X : Finset (Fin N)} {Y S : Fin 3 → Finset (Fin N)} {h : Fin 3 → ℕ}
    {ν : Fin 3 → Fin N → ℝ} {β : Fin 3 → ℝ}
    (hw : MultiWalk c I X0 (fun _ => W) h X Y)
    (hS : ∀ j ∈ I, S j ⊆ Y j ∧ (S j).Nonempty)
    (hdom : (ν, β) ∈ multiDom I S)
    (hVpos : 0 < multiV c I p n X S ν β)
    (hβbd : ∀ j ∈ I, 0 < β j ∧ β j < 1 - p j)
    (hνpos : ∀ j ∈ I, ∀ y ∈ S j, 0 < ν j y)
    (hglob : ∀ (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)) (h' : Fin 3 → ℕ)
       (S' : Fin 3 → Finset (Fin N)) (ν' : Fin 3 → Fin N → ℝ) (β' : Fin 3 → ℝ),
       MultiWalk c I X0 (fun _ => W) h' X' Y' →
       (∀ j ∈ I, S' j ⊆ Y' j ∧ (S' j).Nonempty) →
       (ν', β') ∈ multiDom I S' →
       multiObj c I p L u η n X' h' S' ν' β' ≤ multiObj c I p L u η n X h S ν β)
    (Ctv_col Ctil_col : Fin 3 → ℝ) (Ctil_sum c_aux E_aux : ℝ)
    (hCtv_nn : ∀ j ∈ I, 0 ≤ Ctv_col j)
    (hCtil_eq : ∀ j, Ctil_col j = max (1 / p j) (1 / (1 - p j)) / p j +
      L j * max (Real.exp (-1)) (max (1 / p j) (1 / (1 - p j)) * Real.log (max (1 / p j) (1 / (1 - p j)))) * Ctv_col j +
      max (4 * Real.exp (-2)) ((max (1 / p j) (1 / (1 - p j))) ^ 2 * (Real.log (max (1 / p j) (1 / (1 - p j)))) ^ 2) * (L j) ^ 2)
    (hCtil_sum_eq : Ctil_sum = ∑ j ∈ I, Ctil_col j)
    (hCtil_le1 : Ctil_sum / Real.sqrt (n : ℝ) ≤ 1)
    (hc_aux_pos : 0 < c_aux)
    (hc_aux_box : ∀ j ∈ I, -p j / (1 - p j) ≤ -c_aux ∧ c_aux ≤ 1)
    (hE_aux_eq : E_aux = 1 + ∑ j ∈ I, (Real.exp (L j * divK (p j) c_aux + 1) + Real.exp (L j * divK (p j) (-c_aux) + 1)))
    (hclose1 : ∀ j ∈ I,
      (∑ y ∈ S j, |(ν j y) ^ ((n : ℝ) / ((n : ℝ) - L j)) / ∑ z ∈ S j, (ν j z) ^ ((n : ℝ) / ((n : ℝ) - L j)) - ν j y|) ≤ Ctv_col j / (n : ℝ)) :
    let G0 : Finset (Fin N) := X.filter fun i => ∀ m ∈ I, 0 < colMean c m (S m) (ν m) i - p m - β m
    let q_c : Fin 3 → ℝ := fun j => (n : ℝ) / ((n : ℝ) - L j)
    let lam_c : Fin 3 → Fin N → ℝ := fun j y => (ν j y) ^ (q_c j) / ∑ z ∈ S j, (ν j z) ^ (q_c j)
    let ρ_c : Fin 3 → Fin N → ℝ := fun j i =>
      (colMean c j (S j) (ν j) i / (colMean c j (S j) (ν j) i - p j - β j)) / (2 + p j / β j)
    let μ : Fin N → ℝ := fun i => (∏ m ∈ I, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n) / multiV c I p n X S ν β
    let G : Finset (Fin N) := G0.filter fun i => ∀ j ∈ I,
      |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      |ρ_c j i - 1| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ))
    let x_mat : Fin 3 → Fin N → Fin N → ℝ := fun j v i =>
      (n : ℝ) * (2 + p j / β j) * ∑ y ∈ S j, ν j y *
        (adjInd c j v y / colMean c j (S j) (ν j) v - 1) *
        (adjInd c j i y / colMean c j (S j) (ν j) i - 1)
    let H_kern : (Fin 3 → ℝ) → Fin N → Fin N → ℝ := fun t v i =>
      ∏ j ∈ I, (max 0 (1 + t j * x_mat j v i * ρ_c j i / (n : ℝ))) ^ n
    (∀ (v : Fin N) (_ : v ∈ G) (t : Fin 3 → ℝ),
      (∀ j ∈ I, -p j / (1 - p j) ≤ t j ∧ t j ≤ 1) →
      ∑ i ∈ G, μ i * H_kern t v i ≤ Real.exp ((∑ j ∈ I, L j * divK (p j) (t j)) + Ctil_sum / Real.sqrt (n : ℝ))) ∧
    (∀ (v : Fin N) (_ : v ∈ G) (a : Fin 3) (t : Fin 3 → ℝ),
      (∀ j ∈ I, -p j / (1 - p j) ≤ t j ∧ t j ≤ 1) → (a ∈ I → t a = 1) →
      ∑ i ∈ colorNbhd c G a v, μ i * H_kern t v i ≤
        Real.exp ((∑ j ∈ I, L j * divK (p j) (t j)) - u a + Ctil_sum / Real.sqrt (n : ℝ))) ∧
    (∀ (k : ℕ), 1 ≤ k → k ≤ n → ∀ v ∈ G, ∀ j ∈ I,
      ∑ i ∈ G, μ i * |x_mat j v i| ^ k ≤ (4 * (k : ℝ) / c_aux) ^ k * (2 * E_aux)) := by
  open scoped Classical in
  intro G0 q_c lam_c ρ_c μ G x_mat H_kern
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hμ_nn : ∀ i ∈ G0, 0 ≤ μ i := fun i _ =>
    div_nonneg (Finset.prod_nonneg fun m _ => pow_nonneg (mul_nonneg (hdom.2.2.2 m).1 (le_max_left _ _)) n) (le_of_lt hVpos)
  have hrow_id : ∀ (v : Fin N) (hv : v ∈ G) (i : Fin N) (hi : i ∈ G) (t : Fin 3 → ℝ) (j : Fin 3) (hj : j ∈ I),
      let mv := colMean c j (S j) (ν j) v
      let g : Fin N → ℝ := fun y => 1 + t j * (adjInd c j v y / mv - 1)
      let T := (S j).filter fun y => 0 < g y
      (∀ y ∈ S j, 0 ≤ g y) →
      (∑ y ∈ T, (ν j y * g y) * (adjInd c j i y - p j - β j)) / (colMean c j (S j) (ν j) i - p j - β j) =
        1 + t j * x_mat j v i * ρ_c j i / (n : ℝ) := by
    intro v hv i hi t j hj mv g T hg_nn
    have hiG0 : i ∈ G0 := (Finset.mem_filter.mp hi).1
    have hvG0 : v ∈ G0 := (Finset.mem_filter.mp hv).1
    have hzi : 0 < colMean c j (S j) (ν j) i - p j - β j := (Finset.mem_filter.mp hiG0).2 j hj
    have hzv : 0 < colMean c j (S j) (ν j) v - p j - β j := (Finset.mem_filter.mp hvG0).2 j hj
    have hmi : 0 < colMean c j (S j) (ν j) i := by linarith only [hzi, hp0 j hj, (hβbd j hj).1]
    have hmv : 0 < mv := by dsimp [mv]; linarith only [hzv, hp0 j hj, (hβbd j hj).1]
    have hfilt : ∑ y ∈ T, (ν j y * g y) * (adjInd c j i y - p j - β j) =
        ∑ y ∈ S j, (ν j y * g y) * (adjInd c j i y - p j - β j) := by
      dsimp [T]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy => ?_
      split_ifs with hgp
      · rfl
      · push Not at hgp; rw [le_antisymm hgp (hg_nn y hy), mul_zero, zero_mul]
    rw [hfilt]
    have hmean0 : ∑ y ∈ S j, ν j y * (adjInd c j v y / mv - 1) = 0 := by
      have h1 : ∑ y ∈ S j, ν j y * (adjInd c j v y / mv - 1) =
          (∑ y ∈ S j, ν j y * adjInd c j v y) / mv - ∑ y ∈ S j, ν j y := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1, (hdom.2.1 j hj).1]; change mv / mv - 1 = 0; rw [div_self (ne_of_gt hmv), sub_self]
    have hbase_i : ∑ y ∈ S j, ν j y * (adjInd c j i y - p j - β j) = colMean c j (S j) (ν j) i - p j - β j := by
      unfold colMean
      have h1 : ∑ y ∈ S j, ν j y * (adjInd c j i y - p j - β j) =
          (∑ y ∈ S j, ν j y * adjInd c j i y) - (p j + β j) * ∑ y ∈ S j, ν j y := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1, (hdom.2.1 j hj).1]; ring
    have hcross : ∑ y ∈ S j, (ν j y * g y) * (adjInd c j i y - p j - β j) =
        (colMean c j (S j) (ν j) i - p j - β j) +
        t j * colMean c j (S j) (ν j) i * ∑ y ∈ S j, ν j y * (adjInd c j v y / mv - 1) * (adjInd c j i y / colMean c j (S j) (ν j) i - 1) := by
      have hsplit : ∑ y ∈ S j, (ν j y * g y) * (adjInd c j i y - p j - β j) =
          (∑ y ∈ S j, ν j y * (adjInd c j i y - p j - β j)) +
          t j * (∑ y ∈ S j, ν j y * (adjInd c j v y / mv - 1) * (adjInd c j i y - colMean c j (S j) (ν j) i)) +
          t j * (colMean c j (S j) (ν j) i - p j - β j) * (∑ y ∈ S j, ν j y * (adjInd c j v y / mv - 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by dsimp [g]; ring
      rw [hsplit, hbase_i, hmean0, mul_zero, add_zero]
      congr 1; rw [mul_assoc]
      refine congrArg (t j * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hmi_ne : colMean c j (S j) (ν j) i ≠ 0 := ne_of_gt hmi
      have hsub_eq : colMean c j (S j) (ν j) i * (adjInd c j i y / colMean c j (S j) (ν j) i - 1) =
          adjInd c j i y - colMean c j (S j) (ν j) i := by
        rw [mul_sub, mul_div_cancel₀ _ hmi_ne, mul_one]
      linear_combination -(ν j y * (adjInd c j v y / mv - 1)) * hsub_eq
    rw [hcross, add_div, div_self (ne_of_gt hzi)]
    congr 1
    set Ssum : ℝ := ∑ y ∈ S j, ν j y * (adjInd c j v y / mv - 1) * (adjInd c j i y / colMean c j (S j) (ν j) i - 1)
    set mi : ℝ := colMean c j (S j) (ν j) i
    set zi : ℝ := mi - p j - β j
    set c2 : ℝ := 2 + p j / β j
    have h2pb : 0 < c2 := by dsimp [c2]; linarith only [div_pos (hp0 j hj) (hβbd j hj).1]
    have hx_eq : x_mat j v i = (n : ℝ) * c2 * Ssum := rfl
    have hρ_eq : ρ_c j i = (mi / zi) / c2 := rfl
    rw [hx_eq, hρ_eq]
    exact row_id_alg (t j) mi zi (n : ℝ) c2 Ssum (ne_of_gt hzi) (ne_of_gt hnpos) (ne_of_gt h2pb)
  have htilt_unrest : ∀ (v : Fin N) (_ : v ∈ G) (t : Fin 3 → ℝ),
      (∀ j ∈ I, -p j / (1 - p j) ≤ t j ∧ t j ≤ 1) →
      ∑ i ∈ G, μ i * H_kern t v i ≤ Real.exp ((∑ j ∈ I, L j * divK (p j) (t j)) + Ctil_sum / Real.sqrt (n : ℝ)) := by
    intro v hv t htbox
    have hvG0 : v ∈ G0 := (Finset.mem_filter.mp hv).1
    have hv_err := (Finset.mem_filter.mp hv).2
    let g_fn : Fin 3 → Fin N → ℝ := fun j y => 1 + t j * (adjInd c j v y / colMean c j (S j) (ν j) v - 1)
    let T_set : Fin 3 → Finset (Fin N) := fun j => (S j).filter fun y => 0 < g_fn j y
    have hcol_bd : ∀ j ∈ I,
        (T_set j).Nonempty ∧ (∀ y ∈ S j, 0 ≤ g_fn j y) ∧
        ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) ≤
          Real.exp (L j * divK (p j) (t j) + Ctil_col j / Real.sqrt (n : ℝ)) := fun j hj => by
      have hzv : 0 < colMean c j (S j) (ν j) v - p j - β j := (Finset.mem_filter.mp hvG0).2 j hj
      have hmv_gt : p j < colMean c j (S j) (ν j) v := by linarith only [hzv, (hβbd j hj).1]
      have h2L_le : 2 * L j ≤ (n : ℝ) := by linarith only [hn_2L2 j hj]
      have hve1 := (hv_err j hj).1
      dsimp only [lam_c, q_c] at hve1
      exact tilt_col_norm_bound_eval (Ctv := Ctv_col j) (Ctil := Ctil_col j) c n
        (hS j hj).2 (hp0 j hj) (hp1 j hj) (hL0 j hj) h2L_le hn3 (hνpos j hj) (hdom.2.1 j hj).1
        hmv_gt (htbox j hj).1 (htbox j hj).2 (hCtv_nn j hj) (hCtil_eq j) (hclose1 j hj) hve1
    have hmp := multi_col_pert_bound c I p L u η n hLn hη hS hdom hVpos (fun m hm => (hβbd m hm).1) hglob hw
      (Finset.Subset.refl X) (T := T_set)
      (fun j hj => ⟨(Finset.filter_subset _ _).trans (hS j hj).1, Finset.filter_subset _ _, (hcol_bd j hj).1⟩)
      (w := fun j y => ν j y * g_fn j y)
      (fun j hj y hy => mul_pos (hνpos j hj y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2)
    dsimp only at hmp
    rw [sub_self, Real.exp_zero, one_mul] at hmp
    have hGsub : G ⊆ G0 ∩ X := fun i hi => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1⟩
    have hlhs : ∑ i ∈ G, μ i * H_kern t v i ≤
        ∑ i ∈ G0 ∩ X, μ i * ∏ j ∈ I,
          (max 0 (∑ y ∈ T_set j, (ν j y * g_fn j y) * (adjInd c j i y - p j - β j)) /
            (colMean c j (S j) (ν j) i - p j - β j)) ^ n := by
      refine le_trans (Finset.sum_le_sum fun i hi => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hGsub fun i hi _ =>
          mul_nonneg (hμ_nn i (Finset.mem_inter.mp hi).1) (Finset.prod_nonneg fun j hj => pow_nonneg (div_nonneg (le_max_left _ _) (le_of_lt ((Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2 j hj))) n))
      have heq : H_kern t v i = ∏ j ∈ I, (max 0 (∑ y ∈ T_set j, (ν j y * g_fn j y) * (adjInd c j i y - p j - β j)) /
          (colMean c j (S j) (ν j) i - p j - β j)) ^ n := by
        dsimp [H_kern]; refine Finset.prod_congr rfl fun j hj => ?_
        have hzi : 0 < colMean c j (S j) (ν j) i - p j - β j := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2 j hj
        rw [← hrow_id v hv i hi t j hj (hcol_bd j hj).2.1, max_zero_div_of_pos hzi]
      rw [heq]
    have hrhs : ∏ j ∈ I, ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) *
          (((T_set j).card : ℝ) / ((S j).card : ℝ)) ^ η ≤
        Real.exp ((∑ j ∈ I, L j * divK (p j) (t j)) + Ctil_sum / Real.sqrt (n : ℝ)) := by
      calc ∏ j ∈ I, ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) *
            (((T_set j).card : ℝ) / ((S j).card : ℝ)) ^ η
          ≤ ∏ j ∈ I, Real.exp (L j * divK (p j) (t j) + Ctil_col j / Real.sqrt (n : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun j hj => by
              have hlt_pos : 0 ≤ (∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j)) :=
                div_nonneg (Finset.sum_nonneg fun y hy => Real.rpow_nonneg (le_of_lt (mul_pos (hνpos j hj y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2)) _)
                  (le_of_lt (lq_sum_pos (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 (div_pos hnpos (sub_pos.mpr (hLn j hj).2))))
              exact mul_nonneg (Real.rpow_nonneg hlt_pos _) (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) fun j hj => ?_
            have hcard_le1 : (((T_set j).card : ℝ) / ((S j).card : ℝ)) ^ η ≤ 1 := by
              have hcs : (0 : ℝ) < (S j).card := by exact_mod_cast (hS j hj).2.card_pos
              have hle : ((T_set j).card : ℝ) / ((S j).card : ℝ) ≤ 1 :=
                (div_le_one hcs).mpr (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
              exact Real.rpow_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hle (le_of_lt hη)
            have hb := (hcol_bd j hj).2.2
            have hnn : 0 ≤ ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) :=
              Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun y hy => Real.rpow_nonneg (le_of_lt (mul_pos (hνpos j hj y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2)) _)
                (le_of_lt (lq_sum_pos (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 (div_pos hnpos (sub_pos.mpr (hLn j hj).2))))) _
            calc ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) *
                  (((T_set j).card : ℝ) / ((S j).card : ℝ)) ^ η
                ≤ ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) * 1 :=
                  mul_le_mul_of_nonneg_left hcard_le1 hnn
              _ ≤ Real.exp (L j * divK (p j) (t j) + Ctil_col j / Real.sqrt (n : ℝ)) := by linarith only [hb]
        _ = Real.exp ((∑ j ∈ I, L j * divK (p j) (t j)) + Ctil_sum / Real.sqrt (n : ℝ)) := by
            rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← hCtil_sum_eq]
    exact le_trans hlhs (le_trans hmp hrhs)
  have htilt_resp : ∀ (v : Fin N) (_ : v ∈ G) (a : Fin 3) (t : Fin 3 → ℝ),
      (∀ j ∈ I, -p j / (1 - p j) ≤ t j ∧ t j ≤ 1) → (a ∈ I → t a = 1) →
      ∑ i ∈ colorNbhd c G a v, μ i * H_kern t v i ≤
        Real.exp ((∑ j ∈ I, L j * divK (p j) (t j)) - u a + Ctil_sum / Real.sqrt (n : ℝ)) := by
    intro v hv a t htbox hta1
    by_cases hX1ne : (colorNbhd c X a v).Nonempty
    · have hvG0 : v ∈ G0 := (Finset.mem_filter.mp hv).1
      have hvX : v ∈ X := (Finset.mem_filter.mp hvG0).1
      have hv_err := (Finset.mem_filter.mp hv).2
      let g_fn : Fin 3 → Fin N → ℝ := fun j y => 1 + t j * (adjInd c j v y / colMean c j (S j) (ν j) v - 1)
      let T_set : Fin 3 → Finset (Fin N) := fun j => (S j).filter fun y => 0 < g_fn j y
      have hcol_bd : ∀ j ∈ I,
          (T_set j).Nonempty ∧ (∀ y ∈ S j, 0 ≤ g_fn j y) ∧
          ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) ≤
            Real.exp (L j * divK (p j) (t j) + Ctil_col j / Real.sqrt (n : ℝ)) := fun j hj => by
        have hzv : 0 < colMean c j (S j) (ν j) v - p j - β j := (Finset.mem_filter.mp hvG0).2 j hj
        have hmv_gt : p j < colMean c j (S j) (ν j) v := by linarith only [hzv, (hβbd j hj).1]
        have h2L_le : 2 * L j ≤ (n : ℝ) := by linarith only [hn_2L2 j hj]
        have hve1 := (hv_err j hj).1
        dsimp only [lam_c, q_c] at hve1
        exact tilt_col_norm_bound_eval (Ctv := Ctv_col j) (Ctil := Ctil_col j) c n
          (hS j hj).2 (hp0 j hj) (hp1 j hj) (hL0 j hj) h2L_le hn3 (hνpos j hj) (hdom.2.1 j hj).1
          hmv_gt (htbox j hj).1 (htbox j hj).2 (hCtv_nn j hj) (hCtil_eq j) (hclose1 j hj) hve1
      have happend : ∀ {A B : Finset (Fin N)} {YA YB : Fin 3 → Finset (Fin N)} {hA : Fin 3 → ℕ},
          MultiWalk c I A YA hA B YB → v ∈ B → (colorNbhd c B a v).Nonempty →
          MultiWalk c I A YA (Function.update hA a (hA a + 1)) (colorNbhd c B a v)
            (if a ∈ I then Function.update YB a (colorNbhd c (YB a) a v) else YB) := by
        intro A B YA YB hA hwA
        induction hwA with
        | nil _ =>
          intro hvB hB1
          have hupd : Function.update (fun _ : Fin 3 => 0) a ((fun _ : Fin 3 => 0) a + 1) =
              Function.update (fun _ : Fin 3 => 0) a (0 + 1) := rfl
          rw [hupd]
          exact MultiWalk.step hvB hB1 (MultiWalk.nil hB1)
        | @step X1 X2 Y1 Y2 h1 u1 b hu1 hX1' hrest ih =>
          intro hv2 hB1
          have hnext := ih hv2 hB1
          by_cases hab : a = b
          · subst hab
            exact MultiWalk.step hu1 hX1' hnext
          · have hcomm : Function.update (Function.update h1 b (h1 b + 1)) a (Function.update h1 b (h1 b + 1) a + 1) =
                Function.update (Function.update h1 a (h1 a + 1)) b (Function.update h1 a (h1 a + 1) b + 1) := by
              ext z; by_cases hza : z = a <;> by_cases hzb : z = b <;> simp [hza, hzb, hab, Ne.symm hab]
            rw [hcomm]
            exact MultiWalk.step hu1 hX1' hnext
      have hw' := happend hw hvX hX1ne
      have hTsub' : ∀ j ∈ I, T_set j ⊆ (if a ∈ I then Function.update Y a (colorNbhd c (Y a) a v) else Y) j ∧
          T_set j ⊆ S j ∧ (T_set j).Nonempty := fun j hj => by
        refine ⟨?_, Finset.filter_subset _ _, (hcol_bd j hj).1⟩
        split_ifs with haI
        · by_cases hja : j = a
          · subst hja; simp only [Function.update_self]
            intro y hy
            have hyS : y ∈ S j := (Finset.mem_filter.mp hy).1
            have hgy : 0 < g_fn j y := (Finset.mem_filter.mp hy).2
            have hadj : y ≠ v ∧ c v y = j := by
              by_contra hnot
              have : g_fn j y = 0 := by dsimp [g_fn, adjInd]; rw [ite_eq_right hnot, hta1 hj]; ring
              linarith only [hgy, this]
            exact Finset.mem_filter.mpr ⟨(hS j hj).1 hyS, hadj⟩
          · simp only [Function.update_of_ne hja]; exact (Finset.filter_subset _ _).trans (hS j hj).1
        · exact (Finset.filter_subset _ _).trans (hS j hj).1
      have hmp := multi_col_pert_bound c I p L u η n hLn hη hS hdom hVpos (fun m hm => (hβbd m hm).1) hglob hw'
        (Finset.filter_subset _ _) hTsub'
        (w := fun j y => ν j y * g_fn j y)
        (fun j hj y hy => mul_pos (hνpos j hj y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2)
      have hdu : (∑ b : Fin 3, u b * ((Function.update h a (h a + 1) b : ℕ) : ℝ)) - (∑ b : Fin 3, u b * (h b : ℝ)) = u a := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        fin_cases a <;> simp [Function.update] <;> ring
      rw [hdu] at hmp
      have hGnb_sub : colorNbhd c G a v ⊆ G0 ∩ colorNbhd c X a v := fun i hi => by
        have hiG : i ∈ G := (Finset.mem_filter.mp hi).1
        have hcond := (Finset.mem_filter.mp hi).2
        have hiG0 : i ∈ G0 := (Finset.mem_filter.mp hiG).1
        exact Finset.mem_inter.mpr ⟨hiG0, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiG0).1, hcond⟩⟩
      have hlhs : ∑ i ∈ colorNbhd c G a v, μ i * H_kern t v i ≤
          ∑ i ∈ G0 ∩ colorNbhd c X a v, μ i * ∏ j ∈ I,
            (max 0 (∑ y ∈ T_set j, (ν j y * g_fn j y) * (adjInd c j i y - p j - β j)) /
              (colMean c j (S j) (ν j) i - p j - β j)) ^ n := by
        refine le_trans (Finset.sum_le_sum fun i hi => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hGnb_sub fun i hi _ =>
            mul_nonneg (hμ_nn i (Finset.mem_inter.mp hi).1) (Finset.prod_nonneg fun j hj => pow_nonneg (div_nonneg (le_max_left _ _) (le_of_lt ((Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2 j hj))) n))
        have hiG : i ∈ G := (Finset.mem_filter.mp hi).1
        have heq : H_kern t v i = ∏ j ∈ I, (max 0 (∑ y ∈ T_set j, (ν j y * g_fn j y) * (adjInd c j i y - p j - β j)) /
            (colMean c j (S j) (ν j) i - p j - β j)) ^ n := by
          dsimp [H_kern]; refine Finset.prod_congr rfl fun j hj => ?_
          have hzi : 0 < colMean c j (S j) (ν j) i - p j - β j := (Finset.mem_filter.mp (Finset.mem_filter.mp hiG).1).2 j hj
          rw [← hrow_id v hv i hiG t j hj (hcol_bd j hj).2.1, max_zero_div_of_pos hzi]
        rw [heq]
      have hrhs : ∏ j ∈ I, ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) *
            (((T_set j).card : ℝ) / ((S j).card : ℝ)) ^ η ≤
          Real.exp ((∑ j ∈ I, L j * divK (p j) (t j)) + Ctil_sum / Real.sqrt (n : ℝ)) := by
        calc ∏ j ∈ I, ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) *
              (((T_set j).card : ℝ) / ((S j).card : ℝ)) ^ η
            ≤ ∏ j ∈ I, Real.exp (L j * divK (p j) (t j) + Ctil_col j / Real.sqrt (n : ℝ)) := by
              refine Finset.prod_le_prod₀ (fun j hj => by
                have hlt_pos : 0 ≤ (∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j)) :=
                  div_nonneg (Finset.sum_nonneg fun y hy => Real.rpow_nonneg (le_of_lt (mul_pos (hνpos j hj y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2)) _)
                    (le_of_lt (lq_sum_pos (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 (div_pos hnpos (sub_pos.mpr (hLn j hj).2))))
                exact mul_nonneg (Real.rpow_nonneg hlt_pos _) (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) fun j hj => ?_
              have hcard_le1 : (((T_set j).card : ℝ) / ((S j).card : ℝ)) ^ η ≤ 1 := by
                have hcs : (0 : ℝ) < (S j).card := by exact_mod_cast (hS j hj).2.card_pos
                exact Real.rpow_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ((div_le_one hcs).mpr (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))) (le_of_lt hη)
              have hb := (hcol_bd j hj).2.2
              have hnn : 0 ≤ ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) :=
                Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun y hy => Real.rpow_nonneg (le_of_lt (mul_pos (hνpos j hj y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2)) _)
                  (le_of_lt (lq_sum_pos (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 (div_pos hnpos (sub_pos.mpr (hLn j hj).2))))) _
              calc ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) *
                    (((T_set j).card : ℝ) / ((S j).card : ℝ)) ^ η
                  ≤ ((∑ y ∈ T_set j, (ν j y * g_fn j y) ^ (q_c j)) / (∑ y ∈ S j, (ν j y) ^ (q_c j))) ^ ((n : ℝ) - L j) * 1 :=
                    mul_le_mul_of_nonneg_left hcard_le1 hnn
                _ ≤ Real.exp (L j * divK (p j) (t j) + Ctil_col j / Real.sqrt (n : ℝ)) := by linarith only [hb]
          _ = Real.exp ((∑ j ∈ I, L j * divK (p j) (t j)) + Ctil_sum / Real.sqrt (n : ℝ)) := by
              rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← hCtil_sum_eq]
      have hmul := le_trans (mul_le_mul_of_nonneg_left hlhs (le_of_lt (Real.exp_pos (u a)))) (le_trans hmp hrhs)
      have hdiv := mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos (-u a)))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hdiv
      convert hdiv using 2; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hX1ne
      have hGempty : colorNbhd c G a v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
        have hiX : i ∈ colorNbhd c X a v :=
          Finset.filter_subset_filter _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hi
        rw [hX1ne] at hiX; exact Finset.notMem_empty i hiX
      rw [hGempty, Finset.sum_empty]; exact le_of_lt (Real.exp_pos _)
  have hmom : ∀ (k : ℕ), 1 ≤ k → k ≤ n → ∀ v ∈ G, ∀ j ∈ I,
      ∑ i ∈ G, μ i * |x_mat j v i| ^ k ≤ (4 * (k : ℝ) / c_aux) ^ k * (2 * E_aux) := fun k hk1 hkn v hv j hj => by
    have hρ : ∀ i ∈ G, 1 / 2 ≤ ρ_c j i := fun i hi => by
      have herr := ((Finset.mem_filter.mp hi).2 j hj).2
      have h14 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
        have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
        have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 16) h16 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
        have h16eq : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
            show (4 : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
        linarith only [this, h16eq]
      linarith only [(abs_le.mp herr).1, h14]
    have haux_side : ∀ sgn : ℝ, sgn = c_aux ∨ sgn = -c_aux →
        ∑ i ∈ G, μ i * (max 0 (1 + sgn * x_mat j v i * ρ_c j i / (n : ℝ))) ^ n ≤ E_aux := fun sgn hsgn => by
      let t_e : Fin 3 → ℝ := fun m => if m = j then sgn else 0
      have htbox : ∀ m ∈ I, -p m / (1 - p m) ≤ t_e m ∧ t_e m ≤ 1 := fun m hm => by
        dsimp [t_e]; split_ifs with hmj
        · subst hmj; rcases hsgn with hs1 | hs1
          · rw [hs1]; exact ⟨by linarith only [(hc_aux_box m hm).1, hc_aux_pos], (hc_aux_box m hm).2⟩
          · rw [hs1]; exact ⟨(hc_aux_box m hm).1, by linarith only [(hc_aux_box m hm).2, hc_aux_pos]⟩
        · exact ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt (hp0 m hm))) (le_of_lt (sub_pos.mpr (hp1 m hm))), zero_le_one⟩
      have hH_eq : ∀ i ∈ G, H_kern t_e v i = (max 0 (1 + sgn * x_mat j v i * ρ_c j i / (n : ℝ))) ^ n := fun i _ => by
        dsimp [H_kern]; rw [← Finset.mul_prod_erase I _ hj]
        have hrest : ∏ m ∈ I.erase j, (max 0 (1 + t_e m * x_mat m v i * ρ_c m i / (n : ℝ))) ^ n = 1 :=
          Finset.prod_eq_one fun m hm => by
            have hne : m ≠ j := (Finset.mem_erase.mp hm).1
            simp [t_e, hne]
        rw [hrest, mul_one]; simp [t_e]
      have h1 := htilt_unrest v hv t_e htbox
      rw [Finset.sum_congr rfl fun i hi => by rw [hH_eq i hi]] at h1
      have hKL_eq : ∑ m ∈ I, L m * divK (p m) (t_e m) = L j * divK (p j) sgn := by
        rw [← Finset.add_sum_erase I _ hj]
        have hrest : ∑ m ∈ I.erase j, L m * divK (p m) (t_e m) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            have hne : m ≠ j := (Finset.mem_erase.mp hm).1
            simp only [t_e, ite_eq_right hne, divK_zero, mul_zero]
        rw [hrest, add_zero]; simp [t_e]
      rw [hKL_eq] at h1
      have hE_ge : Real.exp (L j * divK (p j) sgn + Ctil_sum / Real.sqrt (n : ℝ)) ≤ E_aux := by
        have hstep1 : Real.exp (L j * divK (p j) sgn + Ctil_sum / Real.sqrt (n : ℝ)) ≤ Real.exp (L j * divK (p j) sgn + 1) :=
          Real.exp_le_exp.mpr (by linarith only [hCtil_le1])
        have hstep2 : Real.exp (L j * divK (p j) sgn + 1) ≤
            Real.exp (L j * divK (p j) c_aux + 1) + Real.exp (L j * divK (p j) (-c_aux) + 1) := by
          rcases hsgn with hs1 | hs1
          · rw [hs1]; linarith only [Real.exp_pos (L j * divK (p j) (-c_aux) + 1)]
          · rw [hs1]; linarith only [Real.exp_pos (L j * divK (p j) c_aux + 1)]
        have hstep3 := Finset.single_le_sum (f := fun m => Real.exp (L m * divK (p m) c_aux + 1) + Real.exp (L m * divK (p m) (-c_aux) + 1))
          (fun m _ => add_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))) hj
        rw [hE_aux_eq]; linarith only [hstep1, hstep2, hstep3]
      exact le_trans h1 hE_ge
    exact coord_moment_bound hc_aux_pos hk1 hkn (fun i hi => hμ_nn i (Finset.mem_filter.mp hi).1) hρ
      (haux_side c_aux (Or.inl rfl)) (haux_side (-c_aux) (Or.inr rfl))
  exact ⟨htilt_unrest, htilt_resp, hmom⟩

private lemma multi_walk_step5_finish
    {I : Finset (Fin 3)} (hI : I.Nonempty)
    {p J u : Fin 3 → ℝ} (η : ℝ)
    (hp0 : ∀ j ∈ I, 0 < p j) (hp1 : ∀ j ∈ I, p j < 1) (hJ0 : ∀ j ∈ I, 0 < J j) (hη : 0 < η)
    {f d : ℝ} (hf0 : 0 < f) (hd0 : 0 < d)
    (hex_n0 : ∃ n0 : ℕ, 16 ≤ n0 ∧ (∀ j ∈ I, 2 * (J j + η) + 2 < (n0 : ℝ)) ∧
      ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W X0 : Finset (Fin N)), W.Nonempty → X0 ⊆ W →
          f * (W.card : ℝ) ≤ (X0.card : ℝ) →
          (∀ v ∈ X0, ∀ j ∈ I, (p j + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W j v).card : ℝ)) →
          ∀ (X : Finset (Fin N)) (Y : Fin 3 → Finset (Fin N)) (h : Fin 3 → ℕ)
            (S : Fin 3 → Finset (Fin N)) (ν : Fin 3 → Fin N → ℝ) (β : Fin 3 → ℝ),
            MultiWalk c I X0 (fun _ => W) h X Y →
            (∀ j ∈ I, S j ⊆ Y j ∧ (S j).Nonempty) →
            (ν, β) ∈ multiDom I S →
            0 < multiV c I p n0 X S ν β →
            (∀ j ∈ I, 0 < β j ∧ β j < 1 - p j) →
            (∀ j ∈ I, ∀ y ∈ S j, 0 < ν j y) →
            (∀ (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)) (h' : Fin 3 → ℕ)
               (S' : Fin 3 → Finset (Fin N)) (ν' : Fin 3 → Fin N → ℝ) (β' : Fin 3 → ℝ),
               MultiWalk c I X0 (fun _ => W) h' X' Y' →
               (∀ j ∈ I, S' j ⊆ Y' j ∧ (S' j).Nonempty) →
               (ν', β') ∈ multiDom I S' →
               multiObj c I p (fun j => J j + η) u η n0 X' h' S' ν' β' ≤
                 multiObj c I p (fun j => J j + η) u η n0 X h S ν β) →
            multiV c I p n0 X S ν β < 1) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W X0 : Finset α), W.Nonempty → X0 ⊆ W →
          f * (W.card : ℝ) ≤ (X0.card : ℝ) →
          (∀ v ∈ X0, ∀ j ∈ I, (p j + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W j v).card : ℝ)) →
          ∀ Dstar : ℝ,
            (∀ (h : Fin 3 → ℕ) (X' : Finset α) (Y' : Fin 3 → Finset α),
              MultiWalk c I X0 (fun _ => W) h X' Y' →
              (∑ j ∈ I, J j * Real.log ((Y' j).card : ℝ)) + (∑ a : Fin 3, u a * (h a : ℝ)) ≤ Dstar) →
            (1 + ∑ j ∈ I, J j) * Real.log (W.card : ℝ) ≤ Dstar + C0 := by
  open scoped Classical in
  let L : Fin 3 → ℝ := fun j => J j + η
  have hL0 : ∀ j ∈ I, 0 < L j := fun j hj => by dsimp [L]; linarith [hJ0 j hj]
  obtain ⟨n0, hn0_16, hn0_2L, hVlt1⟩ := hex_n0
  set C0 : ℝ := max 1 (Real.log (1 / f) + (2 * n0 * I.card : ℝ) * Real.log (1 / d))
  refine ⟨C0, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro α _ c hsym W X0 hW hX0W hX0f hdeg Dstar hDstar
  let eW : W ≃ Fin W.card := W.equivFin
  let embed : Fin W.card → α := fun i => (eW.symm i).1
  have hembed_inj : Function.Injective embed := fun i j hij => eW.symm.injective (Subtype.ext hij)
  let cF : Fin W.card → Fin W.card → Fin 3 := fun i j => c (embed i) (embed j)
  have hsymF : ∀ i j, cF i j = cF j i := fun i j => hsym (embed i) (embed j)
  let WF : Finset (Fin W.card) := Finset.univ
  let X0F : Finset (Fin W.card) := WF.filter fun i => embed i ∈ X0
  have hWF_img : WF.image embed = W := by
    ext x; simp only [Finset.mem_image, WF, Finset.mem_univ, true_and, embed]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (eW.symm i).2, fun hx => ⟨eW ⟨x, hx⟩, by simp⟩⟩
  have hX0F_img : X0F.image embed = X0 := by
    ext x; simp only [Finset.mem_image, X0F, Finset.mem_filter, WF, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hx => ⟨eW ⟨x, hX0W hx⟩, by simpa [embed] using hx, by simp [embed]⟩⟩
  have hWF_card : WF.card = W.card := by simp [WF]
  have hX0F_card : X0F.card = X0.card := by rw [← hX0F_img, Finset.card_image_of_injective _ hembed_inj]
  have hWF_ne : WF.Nonempty := by rw [Finset.nonempty_iff_ne_empty]; intro h0; have := hW.card_pos; rw [← hWF_card, h0] at this; simp at this
  have hdegF : ∀ v ∈ X0F, ∀ j ∈ I, (p j + 2 * d) * (WF.card : ℝ) ≤ ((colorNbhd cF WF j v).card : ℝ) := by
    intro v hv j hj
    have hvX0 : embed v ∈ X0 := (Finset.mem_filter.mp hv).2
    have himg : (colorNbhd cF WF j v).image embed = colorNbhd c W j (embed v) := by
      ext w; simp only [Finset.mem_image, colorNbhd, Finset.mem_filter, WF, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, ⟨hne, hc⟩, rfl⟩; exact ⟨(eW.symm u).2, fun h => hne (hembed_inj h), hc⟩
      · rintro ⟨hw, hne, hc⟩; refine ⟨eW ⟨w, hw⟩, ⟨fun h => hne (by rw [← h]; simp [embed]), ?_⟩, by simp [embed]⟩
        simpa [cF, embed] using hc
    rw [hWF_card, ← Finset.card_image_of_injective _ hembed_inj, himg]
    exact hdeg (embed v) hvX0 j hj
  have hLn0 : ∀ j ∈ I, 0 < L j ∧ L j < (n0 : ℝ) := fun j hj => ⟨hL0 j hj, by linarith [hn0_2L j hj]⟩
  obtain ⟨X, Y, h, S, ν, β, hw, hS, hdom, hVpos, hβbd, hνpos, hMge, hglob⟩ :=
    exists_global_max cF I p L u η n0 hI hp0 hp1 hη hLn0 (by omega) hf0 hd0 hWF_ne (Finset.filter_subset _ _)
      (by rwa [hWF_card, hX0F_card]) hdegF
  have hVlt : multiV cF I p n0 X S ν β < 1 :=
    hVlt1 W.card cF hsymF WF X0F hWF_ne (Finset.filter_subset _ _) (by rwa [hWF_card, hX0F_card]) hdegF
      X Y h S ν β hw hS hdom hVpos hβbd hνpos hglob
  have hw_orig := hw.image_embed embed hembed_inj (fun _ _ => rfl)
  rw [hX0F_img, show (fun _ : Fin 3 => WF.image embed) = (fun _ => W) by ext; simp [hWF_img]] at hw_orig
  have hD := hDstar h (X.image embed) (fun j => (Y j).image embed) hw_orig
  have hY_card : ∀ j ∈ I, ((Y j).image embed).card = (Y j).card := fun j _ => Finset.card_image_of_injective _ hembed_inj
  have hMle_D : multiObj cF I p L u η n0 X h S ν β < Real.exp Dstar := by
    unfold multiObj
    have hprod_le : ∏ j ∈ I, (∑ y ∈ S j, (ν j y) ^ ((n0 : ℝ) / ((n0 : ℝ) - L j))) ^ (-((n0 : ℝ) - L j)) *
        ((S j).card : ℝ) ^ (-η) ≤ Real.exp (∑ j ∈ I, J j * Real.log ((Y j).card : ℝ)) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun j hj => by
        have hqj : 0 < (n0 : ℝ) / ((n0 : ℝ) - L j) := div_pos (by exact_mod_cast (by omega : 0 < n0)) (sub_pos.mpr (hLn0 j hj).2)
        have hls := lq_sum_pos (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 hqj
        have hcs : (0 : ℝ) < (S j).card := by exact_mod_cast (hS j hj).2.card_pos
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hls) _) (Real.rpow_nonneg (le_of_lt hcs) _)) fun j hj => ?_
      have hcs : (0 : ℝ) < (S j).card := by exact_mod_cast (hS j hj).2.card_pos
      have hcy : (0 : ℝ) < (Y j).card := by exact_mod_cast ((hS j hj).2.mono (hS j hj).1).card_pos
      have h1 := lq_inv_pow_le_card (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 (hLn0 j hj).1 (hLn0 j hj).2
      calc (∑ y ∈ S j, (ν j y) ^ ((n0 : ℝ) / ((n0 : ℝ) - L j))) ^ (-((n0 : ℝ) - L j)) * ((S j).card : ℝ) ^ (-η)
          ≤ ((S j).card : ℝ) ^ (L j) * ((S j).card : ℝ) ^ (-η) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hcs) _)
        _ = ((S j).card : ℝ) ^ (J j) := by rw [← Real.rpow_add hcs]; congr 1; dsimp [L]; ring
        _ ≤ ((Y j).card : ℝ) ^ (J j) := Real.rpow_le_rpow (le_of_lt hcs) (by exact_mod_cast Finset.card_le_card (hS j hj).1) (le_of_lt (hJ0 j hj))
        _ = Real.exp (J j * Real.log ((Y j).card : ℝ)) := by rw [Real.rpow_def_of_pos hcy, mul_comm]
    have hD_rew : (∑ j ∈ I, J j * Real.log ((Y j).card : ℝ)) + (∑ a : Fin 3, u a * (h a : ℝ)) ≤ Dstar := by
      have heq : ∑ j ∈ I, J j * Real.log (((Y j).image embed).card : ℝ) = ∑ j ∈ I, J j * Real.log ((Y j).card : ℝ) :=
        Finset.sum_congr rfl fun j hj => by rw [hY_card j hj]
      linarith
    calc Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) * multiV cF I p n0 X S ν β *
          ∏ j ∈ I, (∑ y ∈ S j, (ν j y) ^ ((n0 : ℝ) / ((n0 : ℝ) - L j))) ^ (-((n0 : ℝ) - L j)) * ((S j).card : ℝ) ^ (-η)
        < Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) * 1 *
          ∏ j ∈ I, (∑ y ∈ S j, (ν j y) ^ ((n0 : ℝ) / ((n0 : ℝ) - L j))) ^ (-((n0 : ℝ) - L j)) * ((S j).card : ℝ) ^ (-η) := by
          have hpp : 0 < ∏ j ∈ I, (∑ y ∈ S j, (ν j y) ^ ((n0 : ℝ) / ((n0 : ℝ) - L j))) ^ (-((n0 : ℝ) - L j)) * ((S j).card : ℝ) ^ (-η) :=
            Finset.prod_pos fun j hj => by
              have hqj : 0 < (n0 : ℝ) / ((n0 : ℝ) - L j) := div_pos (by exact_mod_cast (by omega : 0 < n0)) (sub_pos.mpr (hLn0 j hj).2)
              have hls := lq_sum_pos (hS j hj).2 (fun y _ => (hdom.1 j y).1) (hdom.2.1 j hj).1 hqj
              have hcs : (0 : ℝ) < (S j).card := by exact_mod_cast (hS j hj).2.card_pos
              exact mul_pos (Real.rpow_pos_of_pos hls _) (Real.rpow_pos_of_pos hcs _)
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hVlt (Real.exp_pos _)) hpp
      _ ≤ Real.exp (∑ a : Fin 3, u a * (h a : ℝ)) * Real.exp (∑ j ∈ I, J j * Real.log ((Y j).card : ℝ)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hprod_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((∑ j ∈ I, J j * Real.log ((Y j).card : ℝ)) + (∑ a : Fin 3, u a * (h a : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp Dstar := Real.exp_le_exp.mpr hD_rew
  have hLsubη : ∑ j ∈ I, (L j - η) = ∑ j ∈ I, J j := Finset.sum_congr rfl fun j _ => by dsimp [L]; ring
  rw [hWF_card, hLsubη] at hMge
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hlt := lt_of_le_of_lt hMge hMle_D
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos hWpos _)),
    Real.log_mul (ne_of_gt hf0) (by positivity), Real.log_pow, Real.log_rpow hWpos] at hlog
  have hC0_ge : -(Real.log f + (2 * n0 * I.card : ℝ) * Real.log d) ≤ C0 := by
    have h1 : -(Real.log f + (2 * n0 * I.card : ℝ) * Real.log d) =
        Real.log (1 / f) + (2 * n0 * I.card : ℝ) * Real.log (1 / d) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv]; ring
    rw [h1]; exact le_max_right _ _
  have hcast : ((2 * n0 * I.card : ℕ) : ℝ) = (2 * n0 * I.card : ℝ) := by push_cast; ring
  rw [hcast] at hlog
  linarith


public theorem multi_walk_bound
    {I : Finset (Fin 3)} (hI : I.Nonempty)
    {p J u : Fin 3 → ℝ}
    (hp0 : ∀ j ∈ I, 0 < p j) (hp1 : ∀ j ∈ I, p j < 1) (hJ0 : ∀ j ∈ I, 0 < J j)
    {na : Fin 3 → ℕ} {wa : (a : Fin 3) → Fin (na a) → ℝ} {ta : (a : Fin 3) → Fin (na a) → Fin 3 → ℝ}
    {nb : ℕ} {wb : Fin nb → ℝ} {tb : Fin nb → Fin 3 → ℝ}
    (hwa : ∀ a k, 0 ≤ wa a k) (hwb : ∀ k, 0 ≤ wb k)
    (hta_box : ∀ a k, ∀ j ∈ I, -p j / (1 - p j) ≤ ta a k j ∧ ta a k j ≤ 1)
    (hta_act : ∀ a ∈ I, ∀ k, ta a k a = 1)
    (htb_box : ∀ k, ∀ j ∈ I, -p j / (1 - p j) ≤ tb k j ∧ tb k j ≤ 1)
    {C : ℝ} {P : (Fin 3 → ℝ) → ℝ}
    (hP_gram : ∀ (N : ℕ) (G : Finset (Fin N)) (x : Fin 3 → Fin N → Fin N → ℝ) (μ : Fin N → ℝ),
      (∀ j ∈ I, IsFiniteGram G (x j)) → 0 ≤ ∑ v ∈ G, ∑ i ∈ G, μ v * μ i * P (fun j => x j v i))
    (hP_growth : ∃ (dP : ℕ) (AP : ℝ), 0 ≤ AP ∧ ∀ x : Fin 3 → ℝ, |C + P x| ≤ AP * (1 + ∑ j ∈ I, |x j| ^ dP))
    (hpt : ∀ a : Fin 3, ∀ x : Fin 3 → ℝ,
      C + P x ≤ (∑ k : Fin (na a), wa a k * Real.exp (∑ j ∈ I, ta a k j * x j)) +
                (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, tb k j * x j)))
    (hprice : (∑ a : Fin 3, ∑ k : Fin (na a), wa a k * Real.exp ((∑ j ∈ I, J j * divK (p j) (ta a k j)) - u a)) +
              (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, J j * divK (p j) (tb k j))) < C)
    {f d : ℝ} (hf0 : 0 < f) (hd0 : 0 < d) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W X0 : Finset α), W.Nonempty → X0 ⊆ W →
          f * (W.card : ℝ) ≤ (X0.card : ℝ) →
          (∀ v ∈ X0, ∀ j ∈ I, (p j + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W j v).card : ℝ)) →
          ∀ Dstar : ℝ,
            (∀ (h : Fin 3 → ℕ) (X' : Finset α) (Y' : Fin 3 → Finset α),
              MultiWalk c I X0 (fun _ => W) h X' Y' →
              (∑ j ∈ I, J j * Real.log ((Y' j).card : ℝ)) + (∑ a : Fin 3, u a * (h a : ℝ)) ≤ Dstar) →
            (1 + ∑ j ∈ I, J j) * Real.log (W.card : ℝ) ≤ Dstar + C0 := by
  open scoped Classical in
  let Rfun : ℝ → ℝ := fun e =>
    (∑ a : Fin 3, ∑ k : Fin (na a), wa a k * Real.exp ((∑ j ∈ I, (J j + e) * divK (p j) (ta a k j)) - u a)) +
    (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, (J j + e) * divK (p j) (tb k j)))
  have hRcont : Continuous Rfun := by unfold Rfun; fun_prop
  have hR0 : Rfun 0 < C := by simpa [Rfun] using hprice
  obtain ⟨δη, hδη, hRball⟩ := Metric.continuousAt_iff.mp hRcont.continuousAt (C - Rfun 0) (sub_pos.mpr hR0)
  set η : ℝ := δη / 2
  have hη : 0 < η := by positivity
  let L : Fin 3 → ℝ := fun j => J j + η
  have hL0 : ∀ j ∈ I, 0 < L j := fun j hj => by dsimp [L]; linarith [hJ0 j hj]
  have hηL : ∀ j ∈ I, η < L j := fun j hj => by dsimp [L]; linarith [hJ0 j hj]
  set RL : ℝ := Rfun η
  have hRL_lt : RL < C := by
    have h1 := hRball (by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; dsimp [η]; linarith)
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hRL_nn : 0 ≤ RL := by
    dsimp [RL, Rfun]
    exact add_nonneg
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => mul_nonneg (hwa a k) (le_of_lt (Real.exp_pos _)))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hwb k) (le_of_lt (Real.exp_pos _)))
  have hCpos : 0 < C := lt_of_le_of_lt hRL_nn hRL_lt
  set gap : ℝ := C - RL
  have hgap : 0 < gap := sub_pos.mpr hRL_lt
  obtain ⟨dP, AP, hAP_nn, hP_bd⟩ := hP_growth
  let r_col : Fin 3 → ℝ := fun j => η / L j
  let c0_col : Fin 3 → ℝ := fun j => r_col j / 2
  let Cexp_col : Fin 3 → ℝ := fun j => Real.exp (c0_col j) *
    (1 / (1 - Real.exp (c0_col j - r_col j)) + 1 / (1 - Real.exp (c0_col j - 1)))
  let M1_col : Fin 3 → ℝ := fun j => (4 * L j / c0_col j) * Cexp_col j
  let M2_col : Fin 3 → ℝ := fun j => (32 * (L j) ^ 2 / (c0_col j) ^ 2) * Cexp_col j
  let M3_col : Fin 3 → ℝ := fun j => (M1_col j) ^ 2 + M2_col j + M1_col j * M2_col j + (M2_col j) ^ 2 / 4
  have hex_Ctv : ∃ (Ctv_col : Fin 3 → ℝ),
      (∀ j, Ctv_col j = Real.sqrt (8 * M2_col j + 8 * (M1_col j) ^ 2)) ∧
      (∀ j, 0 ≤ Ctv_col j) :=
    ⟨fun j => Real.sqrt (8 * M2_col j + 8 * (M1_col j) ^ 2), fun _ => rfl, fun _ => Real.sqrt_nonneg _⟩
  obtain ⟨Ctv_col, hCtv_col_def, hCtv_col_nn⟩ := hex_Ctv
  have hex_Cvar : ∃ (Cvar_col : Fin 3 → ℝ),
      (∀ j, Cvar_col j = 4 * L j * (8 * M2_col j + 2 * (M1_col j) ^ 2) + (M3_col j) ^ 2) :=
    ⟨fun j => 4 * L j * (8 * M2_col j + 2 * (M1_col j) ^ 2) + (M3_col j) ^ 2, fun _ => rfl⟩
  obtain ⟨Cvar_col, hCvar_col_def⟩ := hex_Cvar
  let Γ_col : Fin 3 → ℝ := fun j => max (1 / p j) (1 / (1 - p j))
  let Λ_col : Fin 3 → ℝ := fun j => max (4 * Real.exp (-2)) ((Γ_col j) ^ 2 * (Real.log (Γ_col j)) ^ 2)
  let Mxl_col : Fin 3 → ℝ := fun j => max (Real.exp (-1)) (Γ_col j * Real.log (Γ_col j))
  have hex_Ctil : ∃ (Ctil_col : Fin 3 → ℝ),
      (∀ j, Ctil_col j = Γ_col j / p j + L j * Mxl_col j * Ctv_col j + Λ_col j * (L j) ^ 2) ∧
      (∀ j ∈ I, 0 ≤ Ctil_col j) := by
    refine ⟨fun j => Γ_col j / p j + L j * Mxl_col j * Ctv_col j + Λ_col j * (L j) ^ 2, fun _ => rfl, fun j hj => ?_⟩
    have hLj := hL0 j hj
    have hΓp : 0 ≤ Γ_col j / p j := div_nonneg (le_trans (div_nonneg zero_le_one (le_of_lt (hp0 j hj))) (le_max_left _ _)) (le_of_lt (hp0 j hj))
    have hMxl_nn : 0 ≤ Mxl_col j := le_trans (le_of_lt (Real.exp_pos _)) (le_max_left _ _)
    have hΛ_nn : 0 ≤ Λ_col j := le_trans (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _))) (le_max_left _ _)
    have hCtv_nn : 0 ≤ Ctv_col j := hCtv_col_nn j
    exact add_nonneg (add_nonneg hΓp (mul_nonneg (mul_nonneg (le_of_lt hLj) hMxl_nn) hCtv_nn)) (mul_nonneg hΛ_nn (sq_nonneg _))
  obtain ⟨Ctil_col, hCtil_col_eq, hCtil_col_nn⟩ := hex_Ctil
  let Ctil_sum : ℝ := ∑ j ∈ I, Ctil_col j
  let Cbad : ℝ := ∑ j ∈ I, (Cvar_col j + 12)
  have hM1_nn_all : ∀ j ∈ I, 0 ≤ M1_col j := fun j hj => by
    have hLj := hL0 j hj
    have hrj : 0 < r_col j := div_pos hη hLj
    have hr1 : r_col j < 1 := (div_lt_one hLj).mpr (hηL j hj)
    have hc0j : 0 < c0_col j := by dsimp [c0_col]; linarith only [hrj]
    have h1 : 0 < 1 - Real.exp (c0_col j - r_col j) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0_col]; linarith only [hrj]))
    have h2 : 0 < 1 - Real.exp (c0_col j - 1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0_col]; linarith only [hrj, hr1]))
    dsimp [M1_col, Cexp_col]; positivity
  have hCvar_nn_all : ∀ j ∈ I, 0 ≤ Cvar_col j := fun j hj => by
    have hLj := hL0 j hj
    have hrj : 0 < r_col j := div_pos hη hLj
    have hr1 : r_col j < 1 := (div_lt_one hLj).mpr (hηL j hj)
    have hc0j : 0 < c0_col j := by dsimp [c0_col]; linarith only [hrj]
    have h1 : 0 < 1 - Real.exp (c0_col j - r_col j) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0_col]; linarith only [hrj]))
    have h2 : 0 < 1 - Real.exp (c0_col j - 1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0_col]; linarith only [hrj, hr1]))
    rw [hCvar_col_def j]; dsimp [M2_col, M1_col, Cexp_col]; positivity
  let c_aux : ℝ := (1 / 2 : ℝ) * min 1 (I.inf' hI fun j => p j / (1 - p j))
  have hc_aux_pos : 0 < c_aux := by
    have hinf : 0 < I.inf' hI fun j => p j / (1 - p j) :=
      (Finset.lt_inf'_iff hI).mpr fun j hj => div_pos (hp0 j hj) (sub_pos.mpr (hp1 j hj))
    dsimp [c_aux]; exact mul_pos (by norm_num) (lt_min one_pos hinf)
  have hc_aux_box : ∀ j ∈ I, -p j / (1 - p j) ≤ -c_aux ∧ c_aux ≤ 1 := fun j hj => by
    have hle1 : c_aux ≤ 1 / 2 := by dsimp [c_aux]; linarith [min_le_left (1 : ℝ) (I.inf' hI fun m => p m / (1 - p m))]
    have hlep : c_aux ≤ p j / (1 - p j) := by
      have h1 : I.inf' hI (fun m => p m / (1 - p m)) ≤ p j / (1 - p j) := Finset.inf'_le _ hj
      have h2 := min_le_right (1 : ℝ) (I.inf' hI fun m => p m / (1 - p m))
      have h3 : 0 < p j / (1 - p j) := div_pos (hp0 j hj) (sub_pos.mpr (hp1 j hj))
      dsimp [c_aux]; linarith
    exact ⟨by rw [neg_div]; linarith, by linarith⟩
  let E_aux : ℝ := 1 + ∑ j ∈ I, (Real.exp (L j * divK (p j) c_aux + 1) + Real.exp (L j * divK (p j) (-c_aux) + 1))
  have hE_aux_pos : 0 < E_aux := by
    dsimp [E_aux]
    have : 0 ≤ ∑ j ∈ I, (Real.exp (L j * divK (p j) c_aux + 1) + Real.exp (L j * divK (p j) (-c_aux) + 1)) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    linarith
  let M_mom : ℕ → ℝ := fun k => (4 * (k : ℝ) / c_aux) ^ k * (2 * E_aux)
  let CP_tail : ℝ := AP * (1 + ∑ _j ∈ I, (M_mom 1 + M_mom (dP + 1)))
  have hCP_nn : 0 ≤ CP_tail := by
    dsimp [CP_tail, M_mom]
    have h1 : 0 ≤ ∑ _j ∈ I, ((4 * (1 : ℝ) / c_aux) ^ 1 * (2 * E_aux) + (4 * ((dP + 1 : ℕ) : ℝ) / c_aux) ^ (dP + 1) * (2 * E_aux)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact mul_nonneg hAP_nn (by linarith)
  set T : ℝ := max 1 (32 * CP_tail / gap)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTpos : 0 < T := lt_of_lt_of_le one_pos hT1
  have htail_bd : 4 * CP_tail / T ≤ gap / 8 := by
    have h1 : 32 * CP_tail / gap ≤ T := le_max_right _ _
    rw [div_le_div_iff₀ hTpos (by norm_num : (0 : ℝ) < 8)]
    have := (div_le_iff₀ hgap).mp h1; linarith
  let M_diag : ℝ := Real.sqrt (2 * AP ^ 2 * (1 + (I.card : ℝ) * ∑ _j ∈ I, M_mom (2 * dP)))
  let M_tilt : ℝ := 1 + (∑ a : Fin 3, ∑ k : Fin (na a), ∑ j ∈ I, |ta a k j|) +
      (∑ k : Fin nb, ∑ j ∈ I, |tb k j|)
  have hMtilt_ge1 : 1 ≤ M_tilt := by
    dsimp [M_tilt]
    have h1 : 0 ≤ ∑ a : Fin 3, ∑ k : Fin (na a), ∑ j ∈ I, |ta a k j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ k : Fin nb, ∑ j ∈ I, |tb k j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let W_tot : ℝ := 1 + (∑ a : Fin 3, ∑ k : Fin (na a), wa a k) + (∑ k : Fin nb, wb k)
  have hWtot_pos : 0 < W_tot := by
    dsimp [W_tot]
    have h1 : 0 ≤ ∑ a : Fin 3, ∑ k : Fin (na a), wa a k :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => hwa a k
    have h2 : 0 ≤ ∑ k : Fin nb, wb k := Finset.sum_nonneg fun k _ => hwb k
    linarith
  have hex_n0 : ∃ n0 : ℕ, 16 ≤ n0 ∧ (∀ j ∈ I, 2 * L j + 2 < (n0 : ℝ)) ∧
      ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W X0 : Finset (Fin N)), W.Nonempty → X0 ⊆ W →
          f * (W.card : ℝ) ≤ (X0.card : ℝ) →
          (∀ v ∈ X0, ∀ j ∈ I, (p j + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W j v).card : ℝ)) →
          ∀ (X : Finset (Fin N)) (Y : Fin 3 → Finset (Fin N)) (h : Fin 3 → ℕ)
            (S : Fin 3 → Finset (Fin N)) (ν : Fin 3 → Fin N → ℝ) (β : Fin 3 → ℝ),
            MultiWalk c I X0 (fun _ => W) h X Y →
            (∀ j ∈ I, S j ⊆ Y j ∧ (S j).Nonempty) →
            (ν, β) ∈ multiDom I S →
            0 < multiV c I p n0 X S ν β →
            (∀ j ∈ I, 0 < β j ∧ β j < 1 - p j) →
            (∀ j ∈ I, ∀ y ∈ S j, 0 < ν j y) →
            (∀ (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)) (h' : Fin 3 → ℕ)
               (S' : Fin 3 → Finset (Fin N)) (ν' : Fin 3 → Fin N → ℝ) (β' : Fin 3 → ℝ),
               MultiWalk c I X0 (fun _ => W) h' X' Y' →
               (∀ j ∈ I, S' j ⊆ Y' j ∧ (S' j).Nonempty) →
               (ν', β') ∈ multiDom I S' →
               multiObj c I p L u η n0 X' h' S' ν' β' ≤ multiObj c I p L u η n0 X h S ν β) →
            multiV c I p n0 X S ν β < 1 := by
    by_contra hcon
    push Not at hcon
    let N_thresh_R : ℝ :=
      max 16
      (max (∑ j ∈ I, (8 * (L j) ^ 2 / η + 2 * L j + 2 * M1_col j + 4))
      (max ((Ctil_sum + 1) ^ 2)
      (max (((16 * C * (Cbad + 1)) / gap) ^ 2)
      (max (((16 * (RL + 1) * (Ctil_sum + 1) * Real.exp 1) / gap) ^ 2)
      (max ((8 * M_diag / gap) + 4)
      (max (4 * M_tilt * T + 4)
      (((64 * W_tot * Real.exp (3 * M_tilt * T + 1) * (3 * M_tilt * T + 12 * M_tilt ^ 2 * T ^ 2)) / gap) ^ 4)))))))
    have hex_n_op : ∃ n : ℕ, 16 ≤ n ∧ 3 ≤ n ∧ dP + 1 ≤ n ∧ 2 * dP ≤ n ∧ N_thresh_R < (n : ℝ) := by
      let n0 : ℕ := max (max 16 (max (dP + 1) (2 * dP))) (Nat.ceil N_thresh_R + 1)
      have h16 : 16 ≤ n0 := le_trans (le_max_left _ _) (le_max_left _ _)
      refine ⟨n0, h16, by omega,
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
      have h1 : N_thresh_R ≤ (Nat.ceil N_thresh_R : ℝ) := Nat.le_ceil N_thresh_R
      have h2 : Nat.ceil N_thresh_R + 1 ≤ n0 := le_max_right _ _
      have h3 : (Nat.ceil N_thresh_R : ℝ) + 1 ≤ (n0 : ℝ) := by exact_mod_cast h2
      linarith
    obtain ⟨n, hn16, hn3, hndP1, hn2dP, hn_gt_R⟩ := hex_n_op
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hcol_sum_lt : ∑ j ∈ I, (8 * (L j) ^ 2 / η + 2 * L j + 2 * M1_col j + 4) < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt_R
    have hn_2L2 : ∀ j ∈ I, 2 * L j + 2 < (n : ℝ) := fun j hj => by
      have hterm_nn : ∀ m ∈ I, 0 ≤ 8 * (L m) ^ 2 / η + 2 * L m + 2 * M1_col m + 4 := fun m hm => by
        have hLm := hL0 m hm
        have hrm : 0 < r_col m := div_pos hη hLm
        have hr1 : r_col m < 1 := (div_lt_one hLm).mpr (hηL m hm)
        have hc0m : 0 < c0_col m := by dsimp [c0_col]; linarith
        have h1 : 0 < 1 - Real.exp (c0_col m - r_col m) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0_col]; linarith))
        have h2 : 0 < 1 - Real.exp (c0_col m - 1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0_col]; linarith))
        have hCm : 0 ≤ Cexp_col m := by dsimp [Cexp_col]; positivity
        have hM1m : 0 ≤ M1_col m := by dsimp [M1_col]; positivity
        have h8m : 0 ≤ 8 * (L m) ^ 2 / η := by positivity
        linarith only [hLm, hM1m, h8m]
      have hle := Finset.single_le_sum hterm_nn hj
      have hLm := hL0 j hj
      have hrm : 0 < r_col j := div_pos hη hLm
      have hr1 : r_col j < 1 := (div_lt_one hLm).mpr (hηL j hj)
      have hc0m : 0 < c0_col j := by dsimp [c0_col]; linarith
      have h1 : 0 < 1 - Real.exp (c0_col j - r_col j) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0_col]; linarith))
      have h2 : 0 < 1 - Real.exp (c0_col j - 1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [c0_col]; linarith))
      have hM1j : 0 ≤ M1_col j := by dsimp [M1_col, Cexp_col]; positivity
      have h8 : 0 ≤ 8 * (L j) ^ 2 / η := by positivity
      linarith
    have hLn : ∀ j ∈ I, 0 < L j ∧ L j < (n : ℝ) := fun j hj => ⟨hL0 j hj, by linarith [hn_2L2 j hj]⟩
    obtain ⟨N, c, hsym, W, X0, hW, hX0W, hX0f, hdeg, X, Y, h, S, ν, β, hw, hS, hdom, hVpos, hβbd, hνpos, hglob, hVge1⟩ :=
      hcon n hn16 hn_2L2
    set V : ℝ := multiV c I p n X S ν β
    set G0 : Finset (Fin N) := X.filter fun i => ∀ m ∈ I, 0 < colMean c m (S m) (ν m) i - p m - β m
    let μ : Fin N → ℝ := fun i => (∏ m ∈ I, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n) / V
    let q_c : Fin 3 → ℝ := fun j => (n : ℝ) / ((n : ℝ) - L j)
    let lam_c : Fin 3 → Fin N → ℝ := fun j y => (ν j y) ^ (q_c j) / ∑ z ∈ S j, (ν j z) ^ (q_c j)
    let ρ_c : Fin 3 → Fin N → ℝ := fun j i =>
      (colMean c j (S j) (ν j) i / (colMean c j (S j) (ν j) i - p j - β j)) / (2 + p j / β j)
    have hμ_nn : ∀ i ∈ G0, 0 ≤ μ i := fun i _ =>
      div_nonneg (Finset.prod_nonneg fun m _ => pow_nonneg (mul_nonneg (hdom.2.2.2 m).1 (le_max_left _ _)) n) (le_of_lt hVpos)
    have hμ_sum : ∑ i ∈ G0, μ i = 1 := by
      dsimp [μ]; rw [← Finset.sum_div]
      have hV_eq : ∑ i ∈ G0, ∏ m ∈ I, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n = V := by
        dsimp [V, multiV, G0]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h1
        · rfl
        · push Not at h1; obtain ⟨m, hmI, hmle⟩ := h1
          symm; apply Finset.prod_eq_zero hmI
          rw [max_eq_left hmle, mul_zero, zero_pow (by omega)]
      rw [hV_eq, div_self (ne_of_gt hVpos)]
    have hμ_atom : ∀ i ∈ G0, μ i ≤ (1 / 4 : ℝ) ^ n := fun i hi => by
      have hprod_le : ∏ m ∈ I, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n ≤ (1 / 4 : ℝ) ^ n := by
        obtain ⟨j0, hj0⟩ := hI
        rw [← Finset.mul_prod_erase I _ hj0]
        have hfac_le : ∀ m ∈ I, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n ≤ (1 / 4 : ℝ) ^ n := fun m hm => by
          have hm1 : colMean c m (S m) (ν m) i ≤ 1 := by
            unfold colMean adjInd
            calc ∑ y ∈ S m, ν m y * (if y ≠ i ∧ c i y = m then (1 : ℝ) else 0)
                ≤ ∑ y ∈ S m, ν m y := Finset.sum_le_sum fun y _ => by split_ifs <;> linarith [(hdom.1 m y).1]
              _ = 1 := (hdom.2.1 m hm).1
          have hzi : 0 < colMean c m (S m) (ν m) i - p m - β m := (Finset.mem_filter.mp hi).2 m hm
          rw [max_eq_right (le_of_lt hzi)]
          have hquad : β m * (colMean c m (S m) (ν m) i - p m - β m) ≤ 1 / 4 := by
            have h1 : colMean c m (S m) (ν m) i - p m - β m ≤ 1 - β m := by linarith [hm1, hp0 m hm]
            have h2 : β m * (1 - β m) ≤ 1 / 4 := by nlinarith [sq_nonneg (β m - 1 / 2)]
            nlinarith [(hβbd m hm).1]
          exact pow_le_pow_left₀ (mul_nonneg (le_of_lt (hβbd m hm).1) (le_of_lt hzi)) hquad n
        have hrest_le1 : ∏ m ∈ I.erase j0, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n ≤ 1 :=
          Finset.prod_le_one₀ (fun m _ => pow_nonneg (mul_nonneg (hdom.2.2.2 m).1 (le_max_left _ _)) n)
            (fun m hm => le_trans (hfac_le m (Finset.mem_erase.mp hm).2) (pow_le_one₀ (by norm_num) (by norm_num)))
        have h0 := hfac_le j0 hj0
        have hnn : 0 ≤ (β j0 * max 0 (colMean c j0 (S j0) (ν j0) i - p j0 - β j0)) ^ n :=
          pow_nonneg (mul_nonneg (hdom.2.2.2 j0).1 (le_max_left _ _)) n
        calc (β j0 * max 0 (colMean c j0 (S j0) (ν j0) i - p j0 - β j0)) ^ n *
              ∏ m ∈ I.erase j0, (β m * max 0 (colMean c m (S m) (ν m) i - p m - β m)) ^ n
            ≤ (β j0 * max 0 (colMean c j0 (S j0) (ν j0) i - p j0 - β j0)) ^ n * 1 :=
              mul_le_mul_of_nonneg_left hrest_le1 hnn
          _ ≤ (1 / 4 : ℝ) ^ n := by linarith
      dsimp [μ]; rw [div_le_iff₀ hVpos]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) n]
    have hclose : ∀ j ∈ I,
        (∑ y ∈ S j, |lam_c j y - ν j y|) ≤ Ctv_col j / (n : ℝ) ∧
        (∑ i ∈ G0, μ i * ((n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)) ^ 2) ≤
          Cvar_col j / (n : ℝ) ^ 2 := fun j hj => by
      have hterm_nn : ∀ m ∈ I, 0 ≤ 8 * (L m) ^ 2 / η + 2 * L m + 2 * M1_col m + 4 := fun m hm => by
        have hLm := hL0 m hm; have hM1m := hM1_nn_all m hm
        have h8 : 0 ≤ 8 * (L m) ^ 2 / η := by positivity
        linarith only [hLm, hM1m, h8]
      have hle := Finset.single_le_sum hterm_nn hj
      have hLj := hL0 j hj; have hM1j := hM1_nn_all j hj
      have h8 : 0 ≤ 8 * (L j) ^ 2 / η := by positivity
      have h2M1_le : 2 * M1_col j ≤ (n : ℝ) := by linarith only [hcol_sum_lt, hle, hLj, hM1j, h8]
      rw [hCtv_col_def j, hCvar_col_def j]
      exact col_lambda_nu_close c I p L u η n hLn hη hn3 hw hS hdom hVpos (fun m hm => (hβbd m hm).1) hνpos hglob
        hj (hp0 j hj) (hηL j hj) (max_le (by linarith only [hcol_sum_lt, hle, hLj, hM1j, h8]) (by linarith only [hcol_sum_lt, hle, hLj, hM1j, h8])) h2M1_le
    set G : Finset (Fin N) := G0.filter fun i => ∀ j ∈ I,
      |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      |ρ_c j i - 1| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ))
    have hμG_ge : 1 - Cbad / Real.sqrt (n : ℝ) ≤ ∑ i ∈ G, μ i := by
      have hcompl : 1 - ∑ i ∈ G, μ i = ∑ i ∈ G0.filter (fun i => ¬∀ j ∈ I,
          |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
          |ρ_c j i - 1| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ))), μ i := by
        have hpart := Finset.sum_filter_add_sum_filter_not G0 (fun i => ∀ j ∈ I,
          |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
          |ρ_c j i - 1| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ))) μ
        rw [hμ_sum] at hpart; dsimp [G]; linarith
      have hbad_le : ∑ i ∈ G0.filter (fun i => ¬∀ j ∈ I,
          |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
          |ρ_c j i - 1| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ))), μ i ≤
          ∑ j ∈ I, ((∑ i ∈ G0.filter (fun i => (n : ℝ) ^ (-(1 / 2 : ℝ)) <
              |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)|), μ i) +
            (∑ i ∈ G0.filter (fun i => (n : ℝ) ^ (-(1 / 4 : ℝ)) < |ρ_c j i - 1|), μ i)) := by
        have hpt : ∀ i ∈ G0,
            (if ¬∀ j ∈ I, |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
                |ρ_c j i - 1| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) then μ i else 0) ≤
            ∑ j ∈ I, ((if (n : ℝ) ^ (-(1 / 2 : ℝ)) < |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)| then μ i else 0) +
              (if (n : ℝ) ^ (-(1 / 4 : ℝ)) < |ρ_c j i - 1| then μ i else 0)) := fun i hi => by
          by_cases hbad : ∀ j ∈ I, |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
              |ρ_c j i - 1| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ))
          · rw [ite_eq_right (not_not.mpr hbad)]
            refine Finset.sum_nonneg fun m _ => add_nonneg ?_ ?_
            · split_ifs <;> linarith only [hμ_nn i hi]
            · split_ifs <;> linarith only [hμ_nn i hi]
          · rw [ite_eq_left hbad]
            push Not at hbad; obtain ⟨j, hj, hfail⟩ := hbad
            have hterm_ge : μ i ≤ (if (n : ℝ) ^ (-(1 / 2 : ℝ)) < |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)| then μ i else 0) +
                (if (n : ℝ) ^ (-(1 / 4 : ℝ)) < |ρ_c j i - 1| then μ i else 0) := by
              by_cases h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) < |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)|
              · rw [ite_eq_left h1]; split_ifs <;> linarith only [hμ_nn i hi]
              · have h2 : (n : ℝ) ^ (-(1 / 4 : ℝ)) < |ρ_c j i - 1| := hfail (not_lt.mp h1)
                rw [ite_eq_right h1, ite_eq_left h2, zero_add]
            refine le_trans hterm_ge (Finset.single_le_sum
              (f := fun m => (if (n : ℝ) ^ (-(1 / 2 : ℝ)) < |(n : ℝ) * ((∑ y ∈ S m, lam_c m y * adjInd c m i y) - colMean c m (S m) (ν m) i)| then μ i else 0) +
                (if (n : ℝ) ^ (-(1 / 4 : ℝ)) < |ρ_c m i - 1| then μ i else 0))
              (fun m _ => add_nonneg ?_ ?_) hj)
            · split_ifs <;> linarith only [hμ_nn i hi]
            · split_ifs <;> linarith only [hμ_nn i hi]
        have hsum_pt := Finset.sum_le_sum hpt
        rw [← Finset.sum_filter] at hsum_pt
        rw [Finset.sum_comm] at hsum_pt
        refine le_trans hsum_pt (Finset.sum_le_sum fun j _ => ?_)
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hterm_j : ∀ j ∈ I,
          (∑ i ∈ G0.filter (fun i => (n : ℝ) ^ (-(1 / 2 : ℝ)) <
              |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)|), μ i) +
          (∑ i ∈ G0.filter (fun i => (n : ℝ) ^ (-(1 / 4 : ℝ)) < |ρ_c j i - 1|), μ i) ≤
          (Cvar_col j + 12) / Real.sqrt (n : ℝ) := fun j hj => by
        have hmarkov : ∑ i ∈ G0.filter (fun i => (n : ℝ) ^ (-(1 / 2 : ℝ)) <
            |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)|), μ i ≤
            Cvar_col j / Real.sqrt (n : ℝ) := by
          have h1 : (1 / (n : ℝ)) * ∑ i ∈ G0.filter (fun i => (n : ℝ) ^ (-(1 / 2 : ℝ)) <
              |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)|), μ i ≤
              Cvar_col j / (n : ℝ) ^ 2 := by
            have hvarj := (hclose j hj).2
            have hlow : (1 / (n : ℝ)) * ∑ i ∈ G0.filter (fun i => (n : ℝ) ^ (-(1 / 2 : ℝ)) <
                |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)|), μ i ≤
                ∑ i ∈ G0, μ i * ((n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)) ^ 2 := by
              rw [Finset.mul_sum]
              refine le_trans (Finset.sum_le_sum fun i hi => ?_)
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => mul_nonneg (hμ_nn i hi) (sq_nonneg _))
              have hgt : (n : ℝ) ^ (-(1 / 2 : ℝ)) < |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)| :=
                (Finset.mem_filter.mp hi).2
              have hsq : 1 / (n : ℝ) ≤ ((n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)) ^ 2 := by
                have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hnpos) _) (le_of_lt hgt) 2
                rw [sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos),
                  show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, ← one_div] at hpow
                exact hpow
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsq (hμ_nn i (Finset.filter_subset _ _ hi))
            exact le_trans hlow hvarj
          have h2 : ∑ i ∈ G0.filter (fun i => (n : ℝ) ^ (-(1 / 2 : ℝ)) <
              |(n : ℝ) * ((∑ y ∈ S j, lam_c j y * adjInd c j i y) - colMean c j (S j) (ν j) i)|), μ i ≤
              Cvar_col j / (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left h1 (le_of_lt hnpos)
            rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hnpos), one_mul,
              show (n : ℝ) * (Cvar_col j / (n : ℝ) ^ 2) = Cvar_col j / (n : ℝ) by field_simp [ne_of_gt hnpos]] at this
            exact this
          have hCvar_nn : 0 ≤ Cvar_col j := hCvar_nn_all j hj
          have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have hsq := Real.mul_self_sqrt (le_of_lt hnpos)
            have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
            nlinarith only [hsq, hs1]
          exact le_trans h2 (div_le_div_of_nonneg_left hCvar_nn hsqrt_pos hsqrt_le)
        have hshiftj := col_shift_concentration c I p L u η n hLn hn16 hw hS hdom hVpos (fun m hm => (hβbd m hm).1) hglob hj (hp0 j hj)
        have hadd := add_le_add hmarkov hshiftj
        rwa [← add_div] at hadd
      have hsum_bad := le_trans hbad_le (Finset.sum_le_sum hterm_j)
      have hrhs_eq : ∑ j ∈ I, (Cvar_col j + 12) / Real.sqrt (n : ℝ) = Cbad / Real.sqrt (n : ℝ) := by
        rw [← Finset.sum_div]
      rw [hrhs_eq] at hsum_bad
      linarith only [hcompl, hsum_bad]
    let x_mat : Fin 3 → Fin N → Fin N → ℝ := fun j v i =>
      (n : ℝ) * (2 + p j / β j) * ∑ y ∈ S j, ν j y *
        (adjInd c j v y / colMean c j (S j) (ν j) v - 1) *
        (adjInd c j i y / colMean c j (S j) (ν j) i - 1)
    let H_kern : (Fin 3 → ℝ) → Fin N → Fin N → ℝ := fun t v i =>
      ∏ j ∈ I, (max 0 (1 + t j * x_mat j v i * ρ_c j i / (n : ℝ))) ^ n
    have hx_gram : ∀ j ∈ I, IsFiniteGram G (x_mat j) := fun j hj => by
      refine isFiniteGram_of_finset G (S j)
        (fun v y => Real.sqrt ((n : ℝ) * (2 + p j / β j) * ν j y) * (adjInd c j v y / colMean c j (S j) (ν j) v - 1)) ?_
      intro v _ i _
      dsimp [x_mat]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hfac_nn : 0 ≤ (n : ℝ) * (2 + p j / β j) * ν j y :=
        mul_nonneg (mul_nonneg (le_of_lt hnpos) (by linarith [div_pos (hp0 j hj) (hβbd j hj).1])) (le_of_lt (hνpos j hj y hy))
      have hsq : Real.sqrt ((n : ℝ) * (2 + p j / β j) * ν j y) * Real.sqrt ((n : ℝ) * (2 + p j / β j) * ν j y) =
          (n : ℝ) * (2 + p j / β j) * ν j y := Real.mul_self_sqrt hfac_nn
      linear_combination (adjInd c j v y / colMean c j (S j) (ν j) v - 1) *
        (adjInd c j i y / colMean c j (S j) (ν j) i - 1) * hsq.symm
    have hCtil_le1 : Ctil_sum / Real.sqrt (n : ℝ) ≤ 1 := by
      have h1 : (Ctil_sum + 1) ^ 2 < (n : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_gt_R
      have hCtil_nn : 0 ≤ Ctil_sum := Finset.sum_nonneg fun j hj => hCtil_col_nn j hj
      have hsq := Real.sqrt_lt_sqrt (by positivity) h1
      rw [Real.sqrt_sq (by linarith only [hCtil_nn])] at hsq
      rw [div_le_one hsqrt_pos]; linarith only [hsq]
    obtain ⟨htilt_unrest, htilt_resp, hmom⟩ :=
      multi_walk_tilt_and_moments c I p L u η n hp0 hp1 hL0 hLn hη hn16 hn3 hn_2L2
        hw hS hdom hVpos hβbd hνpos hglob Ctv_col Ctil_col Ctil_sum c_aux E_aux
        (fun j _ => hCtv_col_nn j) hCtil_col_eq rfl hCtil_le1 hc_aux_pos hc_aux_box rfl
        (fun j hj => (hclose j hj).1)
    have hCtil_nn : 0 ≤ Ctil_sum := Finset.sum_nonneg fun j hj => hCtil_col_nn j hj
    have hCbad_nn : 0 ≤ Cbad := Finset.sum_nonneg fun j hj => by
      have := hCvar_nn_all j hj; linarith
    have hE_aux_ge1 : 1 ≤ E_aux := by
      dsimp [E_aux]
      have : 0 ≤ ∑ j ∈ I, (Real.exp (L j * divK (p j) c_aux + 1) + Real.exp (L j * divK (p j) (-c_aux) + 1)) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      linarith
    have hM_mom_nn : ∀ k, 0 ≤ M_mom k := fun k =>
      mul_nonneg (pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) (le_of_lt hc_aux_pos)) k)
        (by linarith only [hE_aux_pos])
    have hM_mom0 : M_mom 0 = 2 * E_aux := by dsimp [M_mom]; rw [pow_zero, one_mul]
    have hμG_le1 : ∑ i ∈ G, μ i ≤ 1 := by
      rw [← hμ_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hμ_nn i hi
    exact multi_walk_step4_contra c I hI p L u n dP AP hn16 hndP1 hn2dP hwa hwb hta_box hta_act htb_box
      C RL gap Ctil_sum Cbad T E_aux CP_tail M_diag M_tilt W_tot M_mom
      hRL_nn hCpos rfl hgap hAP_nn hCtil_nn hCtil_le1 hCbad_nn hT1 hTpos htail_bd
      hE_aux_pos hE_aux_ge1 hMtilt_ge1 hWtot_pos hM_mom_nn hM_mom0 rfl rfl rfl rfl rfl
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn_gt_R)
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn_gt_R)
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hn_gt_R)
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))) hn_gt_R)
      (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))) hn_gt_R)
      G μ x_mat ρ_c P
      (fun i hi => hμ_nn i (Finset.mem_filter.mp hi).1) hμG_le1 hμG_ge
      (fun i hi => hμ_atom i (Finset.mem_filter.mp hi).1)
      (fun i hi j hj => ((Finset.mem_filter.mp hi).2 j hj).2)
      (hP_gram N G x_mat μ hx_gram) hP_bd hpt htilt_unrest htilt_resp hmom
  exact multi_walk_step5_finish hI η hp0 hp1 hJ0 hη hf0 hd0 hex_n0

end ThreeColorDiagonalRamseyImpl
