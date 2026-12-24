module

public import ThreeColorDiagonalRamseyImpl.StackH2
public import ThreeColorDiagonalRamseyImpl.StackH2Cert
public import ThreeColorDiagonalRamseyImpl.DiagonalH3Data

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp


namespace ThreeColorDiagonalRamseyImpl


private def DiagRegionBound (H3 : ℝ) (R : Set (ℝ × ℝ)) : Prop :=
  ∀ f : ℝ, 0 < f → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ u v, c u v = c v u) →
      ∀ (W X0 : Finset (Fin N)) (k : ℕ), 2 ≤ W.card → X0 ⊆ W → Avoids c W ![k, k, k] →
        f * (W.card : ℝ) ≤ (X0.card : ℝ) →
        (∀ v ∈ X0, ∃ z ∈ R,
          ((colorNbhd c W 0 v).card : ℝ) = (1 - 2 * z.1 - z.2 / 2 + 3 * z.1 * z.2 / 2) * ((W.card : ℝ) - 1) ∧
          ((colorNbhd c W 1 v).card : ℝ) = ((1 - z.2) * z.1 + z.2 * (1 - z.1) / 2) * ((W.card : ℝ) - 1) ∧
          ((colorNbhd c W 2 v).card : ℝ) = z.1 * ((W.card : ℝ) - 1)) →
        Real.log W.card ≤ H3 * (k : ℝ) + C

private lemma DiagRegionBound.union {H3 : ℝ} {R1 R2 : Set (ℝ × ℝ)}
    (h1 : DiagRegionBound H3 R1) (h2 : DiagRegionBound H3 R2) :
    DiagRegionBound H3 (R1 ∪ R2) := by
  open scoped Classical in
  intro f hf
  obtain ⟨C1, hC1, hr1⟩ := h1 (f / 2) (half_pos hf)
  obtain ⟨C2, hC2, hr2⟩ := h2 (f / 2) (half_pos hf)
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), fun N c hsym W X0 k hW2 hX0W hA hX0f hin => ?_⟩
  let X1 : Finset (Fin N) := X0.filter fun v => ∃ z ∈ R1,
    ((colorNbhd c W 0 v).card : ℝ) = (1 - 2 * z.1 - z.2 / 2 + 3 * z.1 * z.2 / 2) * ((W.card : ℝ) - 1) ∧
    ((colorNbhd c W 1 v).card : ℝ) = ((1 - z.2) * z.1 + z.2 * (1 - z.1) / 2) * ((W.card : ℝ) - 1) ∧
    ((colorNbhd c W 2 v).card : ℝ) = z.1 * ((W.card : ℝ) - 1)
  let X2 : Finset (Fin N) := X0.filter fun v => ∃ z ∈ R2,
    ((colorNbhd c W 0 v).card : ℝ) = (1 - 2 * z.1 - z.2 / 2 + 3 * z.1 * z.2 / 2) * ((W.card : ℝ) - 1) ∧
    ((colorNbhd c W 1 v).card : ℝ) = ((1 - z.2) * z.1 + z.2 * (1 - z.1) / 2) * ((W.card : ℝ) - 1) ∧
    ((colorNbhd c W 2 v).card : ℝ) = z.1 * ((W.card : ℝ) - 1)
  have hcov : X0 ⊆ X1 ∪ X2 := by
    intro v hv
    obtain ⟨z, hz, hd⟩ := hin v hv
    rw [Finset.mem_union]
    rcases hz with hz1 | hz2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv, z, hz1, hd⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hv, z, hz2, hd⟩)
  have hcard : (X0.card : ℝ) ≤ (X1.card : ℝ) + (X2.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hcov) (Finset.card_union_le X1 X2)
  by_cases h1big : (f / 2) * (W.card : ℝ) ≤ (X1.card : ℝ)
  · have hbd := hr1 N c hsym W X1 k hW2 ((Finset.filter_subset _ _).trans hX0W) hA h1big
      (fun v hv => (Finset.mem_filter.mp hv).2)
    linarith only [hbd, le_max_left C1 C2]
  · have h2big : (f / 2) * (W.card : ℝ) ≤ (X2.card : ℝ) := by linarith only [hX0f, hcard, h1big]
    have hbd := hr2 N c hsym W X2 k hW2 ((Finset.filter_subset _ _).trans hX0W) hA h2big
      (fun v hv => (Finset.mem_filter.mp hv).2)
    linarith only [hbd, le_max_right C1 C2]


private lemma checkH3Cell_sound {lines : List (ℤ × ℤ)} {H3N c0N c1N cD : ℤ} {cell : H3Cell}
    (hprev : ∀ i (hi : i < lines.length), H2Bound ((lines[i]).1 / DP) ((lines[i]).2 / DP))
    (hcD : 0 < cD) (_hc0 : 0 ≤ c0N) (hc01 : c0N < c1N) (hc1_third : 3 * c1N ≤ cD)
    (hvD : 0 < cell.vD) (_hv0 : 0 ≤ cell.v0N) (hv01 : cell.v0N < cell.v1N) (hv1 : cell.v1N ≤ cell.vD)
    (hchk : checkH3Cell lines H3N c0N c1N cD cell = true) :
    DiagRegionBound ((H3N : ℝ) / DP)
      (Set.Icc ((c0N : ℝ) / cD) ((c1N : ℝ) / cD) ×ˢ Set.Icc ((cell.v0N : ℝ) / cell.vD) ((cell.v1N : ℝ) / cell.vD)) := by
  have hDP : (0 : ℤ) < DP := by unfold DP; positivity
  have hDPR : (0 : ℝ) < DP := by exact_mod_cast hDP
  have hDP2 : (0 : ℤ) < DP2 := by unfold DP2; positivity
  have hDP2R : (0 : ℝ) < DP2 := by exact_mod_cast hDP2
  have hcDR : (0 : ℝ) < cD := by exact_mod_cast hcD
  have hvDR : (0 : ℝ) < cell.vD := by exact_mod_cast hvD
  set H3 : ℝ := (H3N : ℝ) / DP
  set c0 : ℝ := (c0N : ℝ) / cD
  set c1 : ℝ := (c1N : ℝ) / cD
  set v0 : ℝ := (cell.v0N : ℝ) / cell.vD
  set v1 : ℝ := (cell.v1N : ℝ) / cell.vD
  have hc01R : c0 ≤ c1 := div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hc01) (le_of_lt hcDR)
  have hv01R : v0 ≤ v1 := div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hv01) (le_of_lt hvDR)
  have hc1_le : 3 * c1 ≤ 1 := by
    dsimp [c1]; rw [mul_div_assoc', div_le_one hcDR]; exact_mod_cast hc1_third
  have hv1_le1 : v1 ≤ 1 := (div_le_one hvDR).mpr (by exact_mod_cast hv1)
  set q0 : ℝ → ℝ → ℝ := fun c v => 1 - 2 * c - v / 2 + 3 * c * v / 2
  set q1 : ℝ → ℝ → ℝ := fun c v => (1 - v) * c + v * (1 - c) / 2
  set q2 : ℝ → ℝ → ℝ := fun c _ => c
  have hcorner_eq : ∀ (cn vn : ℤ),
      q0 ((cn : ℝ) / cD) ((vn : ℝ) / cell.vD) =
        ((2 * cD * cell.vD - (2 * (cell.vD - vn) * cn + vn * (cD - cn)) - 2 * cn * cell.vD : ℤ) : ℝ) /
          ((2 * cD * cell.vD : ℤ) : ℝ) ∧
      q1 ((cn : ℝ) / cD) ((vn : ℝ) / cell.vD) =
        ((2 * (cell.vD - vn) * cn + vn * (cD - cn) : ℤ) : ℝ) / ((2 * cD * cell.vD : ℤ) : ℝ) ∧
      q2 ((cn : ℝ) / cD) ((vn : ℝ) / cell.vD) =
        ((2 * cn * cell.vD : ℤ) : ℝ) / ((2 * cD * cell.vD : ℤ) : ℝ) := by
    intro cn vn
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [q0, q1, q2] <;> push_cast <;>
      field_simp [ne_of_gt hcDR, ne_of_gt hvDR]; ring
  unfold checkH3Cell at hchk
  by_cases hm1 : cell.mode = 1
  · simp only [hm1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hJ0, hL0⟩, hRN⟩, hRhalf⟩, hh2line⟩, hm1ok⟩
    obtain ⟨hpmin0, hpmin1, hJ0R, hL0R, hRhalfR, _, hy0, hy1, hz0, hz1, ho1a, ho1b⟩ :=
      checkMode1Exact_sound hm1ok
    obtain ⟨C0, hC0, hh2_run⟩ := (checkH2Line_sound hprev hh2line).apply_any
    set J0 : ℝ := (cell.J0N : ℝ) / DP
    set L0 : ℝ := (cell.L0N : ℝ) / DP
    set D0 : ℝ := (cell.D0N : ℝ) / DP
    set RN : ℤ := H3N * DP + cell.J0N * (H3N - cell.D0N - cell.L0N)
    set R : ℝ := (RN : ℝ) / DP2
    set Rhalf : ℝ := ((RN / 2 : ℤ) : ℝ) / DP2
    have hR_eq : R = H3 + J0 * (H3 - D0 - L0) := by
      dsimp [R, RN, H3, J0, D0, L0]; push_cast; unfold DP2 DP; ring
    have h2Rh_le : 2 * Rhalf ≤ R := by
      have hdiv : (2 : ℤ) * (RN / 2) ≤ RN := by omega
      have hdivR : (2 : ℝ) * ((RN / 2 : ℤ) : ℝ) ≤ (RN : ℝ) := by exact_mod_cast hdiv
      dsimp [Rhalf, R]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hdivR (le_of_lt hDP2R)
    intro f hf
    obtain ⟨C1, hC1, hrun⟩ := compact_mode1_lift hpmin0 hpmin1 hy0 hy1 hz0 hz1 hJ0R hf ho1a ho1b
    set Ctot : ℝ := (J0 * C0 + C1) / (1 + J0)
    have hCtot_pos : 0 < Ctot := div_pos (by nlinarith only [hJ0R, hC0, hC1]) (by linarith only [hJ0R])
    refine ⟨Ctot, hCtot_pos, fun N c hsym W X0 k hW2 hX0W hA hX0f hin => ?_⟩
    have hdeg_min : ∀ v ∈ X0,
        (((2 * cD * cell.vD - (2 * (cell.vD - cell.v1N) * c1N + cell.v1N * (cD - c1N)) - 2 * c1N * cell.vD : ℤ) : ℝ) /
          ((2 * cD * cell.vD : ℤ) : ℝ)) * ((W.card : ℝ) - 1) ≤ ((colorNbhd c W 0 v).card : ℝ) := by
      intro v hv
      obtain ⟨z, hz, hd0, _, _⟩ := hin v hv
      rw [hd0, ← (hcorner_eq c1N cell.v1N).1]
      have hdiff : q0 z.1 z.2 - q0 c1 v1 =
          (c1 - z.1) * (2 - 3 * z.2 / 2) + (v1 - z.2) * (1 - 3 * c1) / 2 := by
        dsimp [q0]; ring
      have hqle : q0 c1 v1 ≤ q0 z.1 z.2 := by
        have h1 : 0 ≤ c1 - z.1 := by linarith only [hz.1.2]
        have h2 : 0 ≤ 2 - 3 * z.2 / 2 := by linarith only [hz.2.2, hv1_le1]
        have h3 : 0 ≤ v1 - z.2 := by linarith only [hz.2.2]
        have h4 : 0 ≤ 1 - 3 * c1 := by linarith only [hc1_le]
        nlinarith only [hdiff, h1, h2, h3, h4]
      have hW1 : (0 : ℝ) ≤ (W.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW2
        linarith only [this]
      exact mul_le_mul_of_nonneg_right hqle hW1
    have hDstar : ∀ (h0 h1 h2 : ℕ) (X' Y' : Finset (Fin N)),
        OneWalk c W W h0 h1 h2 X' Y' →
        J0 * L0 * (h0 : ℝ) + Rhalf * (h1 : ℝ) + Rhalf * (h2 : ℝ) + J0 * Real.log (Y'.card : ℝ) ≤
          (1 + J0) * H3 * (k : ℝ) + J0 * C0 := by
      intro h0 h1 h2 X' Y' hw
      obtain ⟨_, _, hY'ne, _, hh0, hh1, hh2, hAY'⟩ :=
        OneWalk.avoids_terminal hsym hw (Finset.Subset.refl W) hA
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hh0 hh1 hh2 hAY'
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      have hA_rec : Avoids (fun u v => σ (c u v)) Y' ![k, k, k - h0] := by
        have hr := hAY'.recolor σ
        have hkeq : (fun i : Fin 3 => (![k - h0, k, k] : Fin 3 → ℕ) (σ.symm i)) = ![k, k, k - h0] :=
          fin3_eq_of_012 (by rw [show σ.symm 0 = 2 by decide]; rfl)
            (by rw [show σ.symm 1 = 1 by decide]; rfl)
            (by rw [show σ.symm 2 = 0 by decide]; rfl)
        rwa [hkeq] at hr
      have hYbd := hh2_run (fun u v => σ (c u v)) (fun u v => congrArg σ (hsym u v)) Y' k (k - h0) hY'ne hA_rec
      have hk_sub : ((k - h0 : ℕ) : ℝ) = (k : ℝ) - (h0 : ℝ) := by rw [Nat.cast_sub (by omega : h0 ≤ k)]
      rw [hk_sub] at hYbd
      have hh1R : (h1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : h1 ≤ k)
      have hh2R : (h2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : h2 ≤ k)
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmulY := mul_le_mul_of_nonneg_left hYbd (le_of_lt hJ0R)
      nlinarith only [hmulY, hh1R, hh2R, hk_nn, hRhalfR, h2Rh_le, hR_eq]
    have hmain := hrun c hsym W X0 hW2 hX0W hX0f hdeg_min ((1 + J0) * H3 * (k : ℝ) + J0 * C0) hDstar
    have hden : 0 < 1 + J0 := by linarith only [hJ0R]
    have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hden)
    have hlhs : (1 + J0) * Real.log (W.card : ℝ) / (1 + J0) = Real.log (W.card : ℝ) := by
      field_simp [ne_of_gt hden]
    have hrhs : ((1 + J0) * H3 * (k : ℝ) + J0 * C0 + C1) / (1 + J0) = H3 * (k : ℝ) + Ctot := by
      dsimp [Ctot]; field_simp [ne_of_gt hden]; ring
    linarith only [hdiv, hlhs, hrhs]
  · have hm1f : (cell.mode == 1) = false := beq_false_of_ne hm1
    simp only [hm1f, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hm2 : cell.mode = 2
    · simp only [hm2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1, hp4⟩, hJ0⟩, hJ0u⟩, hL0⟩, hJ1⟩, hJ1u⟩, hL1⟩, hRN⟩, hh2line0⟩, hh2line1⟩, hk00⟩, hk01⟩, hk10⟩, hk11⟩
      set P := m2ParamOfId cell.prof
      set J0 : ℝ := (cell.J0N : ℝ) / DP
      set L0 : ℝ := (cell.L0N : ℝ) / DP
      set D0 : ℝ := (cell.D0N : ℝ) / DP
      set J1 : ℝ := (cell.J1N : ℝ) / DP
      set L1 : ℝ := (cell.L1N : ℝ) / DP
      set D1 : ℝ := (cell.D1N : ℝ) / DP
      set R : ℝ := ((H3N * DP + cell.J0N * (H3N - cell.D0N - cell.L0N) + cell.J1N * (H3N - cell.D1N - cell.L1N) : ℤ) : ℝ) / DP2
      have hJ0R : 0 < J0 := div_pos (by exact_mod_cast hJ0) hDPR
      have hJ1R : 0 < J1 := div_pos (by exact_mod_cast hJ1) hDPR
      have hRR : 0 < R := div_pos (by exact_mod_cast hRN) hDP2R
      have hJSD : (0 : ℝ) < P.JStarD := by
        dsimp [P]
        interval_cases cell.prof <;> (dsimp [m2ParamOfId, schur2Param1, schur2Param2, schur2Param3, schur2Param4]; norm_num)
      have hJ0uR : J0 ≤ (P.JStarN : ℝ) / P.JStarD := by
        dsimp [J0]; rw [div_le_div_iff₀ hDPR hJSD]; exact_mod_cast hJ0u
      have hJ1uR : J1 ≤ (P.JStarN : ℝ) / P.JStarD := by
        dsimp [J1]; rw [div_le_div_iff₀ hDPR hJSD]; exact_mod_cast hJ1u
      have hR_eq : R = H3 + J0 * (H3 - D0 - L0) + J1 * (H3 - D1 - L1) := by
        dsimp [R, H3, J0, D0, L0, J1, D1, L1]; push_cast; unfold DP2 DP; ring
      obtain ⟨C0, hC0, hh2_run0⟩ := (checkH2Line_sound hprev hh2line0).apply_any
      obtain ⟨C1', hC1', hh2_run1⟩ := (checkH2Line_sound hprev hh2line1).apply_any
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
          Real.exp (J1 * divK (q1 z.1 z.2) ((P.thN : ℝ) / P.thD) - J0 * Real.log (q0 z.1 z.2) - J0 * L0) +
          Real.exp (J0 * divK (q0 z.1 z.2) ((P.thN : ℝ) / P.thD) - J1 * Real.log (q1 z.1 z.2) - J1 * L1) +
          ((P.hN : ℝ) / P.hD) * Real.exp (J0 * divK (q0 z.1 z.2) ((P.tN : ℝ) / P.tD) +
            J1 * divK (q1 z.1 z.2) ((P.tN : ℝ) / P.tD) - R) < (P.CnetN : ℝ) / P.M := by
        intro z hz
        have hlt_c : c0 < c1 := div_lt_div_of_pos_right (show (c0N : ℝ) < (c1N : ℝ) by exact_mod_cast hc01) hcDR
        have hlt_v : v0 < v1 := div_lt_div_of_pos_right (show (cell.v0N : ℝ) < (cell.v1N : ℝ) by exact_mod_cast hv01) hvDR
        obtain ⟨w00, w01, w10, w11, hw00, hw01, hw10, hw11, hwsum, hbil⟩ :=
          rect_bilinear_weights hlt_c hlt_v hz.1.1 hz.1.2 hz.2.1 hz.2.2
        have hq0_comb : q0 z.1 z.2 = w00 * q0 c0 v0 + w01 * q0 c0 v1 + w10 * q0 c1 v0 + w11 * q0 c1 v1 := by
          have := hbil 1 (-2) (-1 / 2) (3 / 2)
          have hrew : ∀ c v : ℝ, (1 : ℝ) + (-2) * c + (-1 / 2) * v + (3 / 2) * (c * v) = q0 c v :=
            fun c v => by dsimp [q0]; ring
          rw [hrew, hrew, hrew, hrew, hrew] at this; exact this
        have hq1_comb : q1 z.1 z.2 = w00 * q1 c0 v0 + w01 * q1 c0 v1 + w10 * q1 c1 v0 + w11 * q1 c1 v1 := by
          have := hbil 0 1 (1 / 2) (-3 / 2)
          have hrew : ∀ c v : ℝ, (0 : ℝ) + 1 * c + (1 / 2) * v + (-3 / 2) * (c * v) = q1 c v :=
            fun c v => by dsimp [q1]; ring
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
          Real.exp (J1 * divK (q 1) ((P.thN : ℝ) / P.thD) - J0 * Real.log (q 0) - J0 * L0) +
          Real.exp (J0 * divK (q 0) ((P.thN : ℝ) / P.thD) - J1 * Real.log (q 1) - J1 * L1) +
          ((P.hN : ℝ) / P.hD) * Real.exp (J0 * divK (q 0) ((P.tN : ℝ) / P.tD) +
            J1 * divK (q 1) ((P.tN : ℝ) / P.tD) - R)
        have hconv2 := mode2_cost_convex (u0 := J0 * L0) (u1 := J1 * L1) (u2 := R) hth0 hth1 ht0 ht1 hh0 hJ0R hJ1R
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
      set Ctot : ℝ := (J0 * C0 + J1 * C1' + C1) / (1 + J0 + J1)
      have hCtot_pos : 0 < Ctot := div_pos (by nlinarith only [hJ0R, hC0, hJ1R, hC1', hC1]) (by linarith only [hJ0R, hJ1R])
      refine ⟨Ctot, hCtot_pos, fun N c hsym W X0 k hW2 hX0W hA hX0f hin => ?_⟩
      have hDstar : ∀ (h : Fin 3 → ℕ) (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)),
          MultiWalk c ({0, 1} : Finset (Fin 3)) X0 (fun _ => W) h X' Y' →
          J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
            (J0 * L0 * (h 0 : ℝ) + J1 * L1 * (h 1 : ℝ) + R * (h 2 : ℝ)) ≤
            (1 + J0 + J1) * H3 * (k : ℝ) + (J0 * C0 + J1 * C1') := by
        intro h X' Y' hw
        have hinv := hw.invariants (fun _ _ => hX0W)
        have hA0_raw := hw.avoids_terminal hsym (fun _ _ => hX0W) (by simp : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hA
        have hA1_raw := hw.avoids_terminal hsym (fun _ _ => hX0W) (by simp : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hA
        have hstep2 := hw.step_le_avoid hsym ![k, k, k] (fun col S hS hcard => hA col S (hS.trans hX0W) hcard) 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hA0_raw hA1_raw hstep2
        have hY0ne : (Y' 0).Nonempty := (hinv.2.2.1 0 (by simp)).2.2
        have hY1ne : (Y' 1).Nonempty := (hinv.2.2.1 1 (by simp)).2.2
        let σ0 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have hAY0 : Avoids (fun u v => σ0 (c u v)) (Y' 0) ![k, k, k - h 0] := by
          have hr := hA0_raw.1.recolor σ0
          have hkeq : (fun i : Fin 3 => Function.update (![k, k, k] : Fin 3 → ℕ) 0 (k - h 0) (σ0.symm i)) = ![k, k, k - h 0] :=
            fin3_eq_of_012 (by rw [show σ0.symm 0 = 2 by decide]; simp)
              (by rw [show σ0.symm 1 = 1 by decide]; simp)
              (by rw [show σ0.symm 2 = 0 by decide]; simp)
          rwa [hkeq] at hr
        have hY0bd := hh2_run0 (fun u v => σ0 (c u v)) (fun u v => congrArg σ0 (hsym u v)) (Y' 0) k (k - h 0) hY0ne hAY0
        let σ1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        have hAY1 : Avoids (fun u v => σ1 (c u v)) (Y' 1) ![k, k, k - h 1] := by
          have hr := hA1_raw.1.recolor σ1
          have hkeq : (fun i : Fin 3 => Function.update (![k, k, k] : Fin 3 → ℕ) 1 (k - h 1) (σ1.symm i)) = ![k, k, k - h 1] :=
            fin3_eq_of_012 (by rw [show σ1.symm 0 = 0 by decide]; simp)
              (by rw [show σ1.symm 1 = 2 by decide]; simp)
              (by rw [show σ1.symm 2 = 1 by decide]; simp)
          rwa [hkeq] at hr
        have hY1bd := hh2_run1 (fun u v => σ1 (c u v)) (fun u v => congrArg σ1 (hsym u v)) (Y' 1) k (k - h 1) hY1ne hAY1
        have hs0 : ((k - h 0 : ℕ) : ℝ) = (k : ℝ) - (h 0 : ℝ) := by rw [Nat.cast_sub (by omega : h 0 ≤ k)]
        have hs1 : ((k - h 1 : ℕ) : ℝ) = (k : ℝ) - (h 1 : ℝ) := by rw [Nat.cast_sub (by omega : h 1 ≤ k)]
        rw [hs0] at hY0bd; rw [hs1] at hY1bd
        have hh2R : (h 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : h 2 ≤ k)
        have hm0 := mul_le_mul_of_nonneg_left hY0bd (le_of_lt hJ0R)
        have hm1 := mul_le_mul_of_nonneg_left hY1bd (le_of_lt hJ1R)
        nlinarith only [hm0, hm1, hh2R, hRR, hR_eq]
      have hmain := hrun c hsym W X0 hW2 hX0W hX0f
        (fun v hv => by obtain ⟨z, hz, hd0, hd1, _⟩ := hin v hv; exact ⟨z, hz, hd0, hd1⟩)
        ((1 + J0 + J1) * H3 * (k : ℝ) + (J0 * C0 + J1 * C1')) hDstar
      have hden : 0 < 1 + J0 + J1 := by linarith only [hJ0R, hJ1R]
      have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hden)
      have hlhs : (1 + J0 + J1) * Real.log (W.card : ℝ) / (1 + J0 + J1) = Real.log (W.card : ℝ) := by
        field_simp [ne_of_gt hden]
      have hrhs : ((1 + J0 + J1) * H3 * (k : ℝ) + (J0 * C0 + J1 * C1') + C1) / (1 + J0 + J1) =
          H3 * (k : ℝ) + Ctot := by
        dsimp [Ctot]; field_simp [ne_of_gt hden]; ring
      linarith only [hdiv, hlhs, hrhs]
    · have hm2f : (cell.mode == 2) = false := beq_false_of_ne hm2
      simp only [hm2f, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hm3 : cell.mode = 3
      · simp only [hm3, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hJ0, hJ0u⟩, hL0⟩, hJ1⟩, hJ1u⟩, hL1⟩, hJ2⟩, hJ2u⟩, hL2⟩, hRN⟩, hh2line0⟩, hh2line1⟩, hh2line2⟩, hk00⟩, hk01⟩, hk10⟩, hk11⟩
        set J0 : ℝ := (cell.J0N : ℝ) / DP
        set L0 : ℝ := (cell.L0N : ℝ) / DP
        set D0 : ℝ := (cell.D0N : ℝ) / DP
        set J1 : ℝ := (cell.J1N : ℝ) / DP
        set L1 : ℝ := (cell.L1N : ℝ) / DP
        set D1 : ℝ := (cell.D1N : ℝ) / DP
        set J2 : ℝ := (cell.J2N : ℝ) / DP
        set L2 : ℝ := (cell.L2N : ℝ) / DP
        set D2 : ℝ := (cell.D2N : ℝ) / DP
        set R : ℝ := ((H3N * DP + cell.J0N * (H3N - cell.D0N - cell.L0N) + cell.J1N * (H3N - cell.D1N - cell.L1N) + cell.J2N * (H3N - cell.D2N - cell.L2N) : ℤ) : ℝ) / DP2
        have hJ0R : 0 < J0 := div_pos (by exact_mod_cast hJ0) hDPR
        have hJ1R : 0 < J1 := div_pos (by exact_mod_cast hJ1) hDPR
        have hJ2R : 0 < J2 := div_pos (by exact_mod_cast hJ2) hDPR
        have hRR : 0 < R := div_pos (by exact_mod_cast hRN) hDP2R
        have hJ0uR : J0 ≤ 19 / 5 := by dsimp [J0]; rw [div_le_div_iff₀ hDPR (by norm_num)]; exact_mod_cast hJ0u
        have hJ1uR : J1 ≤ 19 / 5 := by dsimp [J1]; rw [div_le_div_iff₀ hDPR (by norm_num)]; exact_mod_cast hJ1u
        have hJ2uR : J2 ≤ 19 / 5 := by dsimp [J2]; rw [div_le_div_iff₀ hDPR (by norm_num)]; exact_mod_cast hJ2u
        have hR_eq : R = H3 + J0 * (H3 - D0 - L0) + J1 * (H3 - D1 - L1) + J2 * (H3 - D2 - L2) := by
          dsimp [R, H3, J0, D0, L0, J1, D1, L1, J2, D2, L2]; push_cast; unfold DP2 DP; ring
        obtain ⟨C0, hC0, hh2_run0⟩ := (checkH2Line_sound hprev hh2line0).apply_any
        obtain ⟨C1', hC1', hh2_run1⟩ := (checkH2Line_sound hprev hh2line1).apply_any
        obtain ⟨C2, hC2, hh2_run2⟩ := (checkH2Line_sound hprev hh2line2).apply_any
        have hsc00 := checkMode3Corner_sound hJ0 hJ1 hJ2 hk00
        have hsc01 := checkMode3Corner_sound hJ0 hJ1 hJ2 hk01
        have hsc10 := checkMode3Corner_sound hJ0 hJ1 hJ2 hk10
        have hsc11 := checkMode3Corner_sound hJ0 hJ1 hJ2 hk11
        have hK_ok : ∀ z ∈ (Set.Icc c0 c1 ×ˢ Set.Icc v0 v1),
            (31 / 200 : ℝ) < q0 z.1 z.2 ∧ q0 z.1 z.2 < 1 ∧
            (31 / 200 : ℝ) < q1 z.1 z.2 ∧ q1 z.1 z.2 < 1 ∧
            (31 / 200 : ℝ) < q2 z.1 z.2 ∧ q2 z.1 z.2 < 1 ∧
            Real.exp (J1 * divK (q1 z.1 z.2) (3 / 10) + J2 * divK (q2 z.1 z.2) (3 / 10) - J0 * Real.log (q0 z.1 z.2) - J0 * L0) +
            Real.exp (J0 * divK (q0 z.1 z.2) (3 / 10) + J2 * divK (q2 z.1 z.2) (3 / 10) - J1 * Real.log (q1 z.1 z.2) - J1 * L1) +
            Real.exp (J0 * divK (q0 z.1 z.2) (3 / 10) + J1 * divK (q1 z.1 z.2) (3 / 10) - J2 * Real.log (q2 z.1 z.2) - J2 * L2) <
            (3581 / 5000 : ℝ) := by
          intro z hz
          have hlt_c : c0 < c1 := div_lt_div_of_pos_right (show (c0N : ℝ) < (c1N : ℝ) by exact_mod_cast hc01) hcDR
          have hlt_v : v0 < v1 := div_lt_div_of_pos_right (show (cell.v0N : ℝ) < (cell.v1N : ℝ) by exact_mod_cast hv01) hvDR
          obtain ⟨w00, w01, w10, w11, hw00, hw01, hw10, hw11, hwsum, hbil⟩ :=
            rect_bilinear_weights hlt_c hlt_v hz.1.1 hz.1.2 hz.2.1 hz.2.2
          have hq0_comb : q0 z.1 z.2 = w00 * q0 c0 v0 + w01 * q0 c0 v1 + w10 * q0 c1 v0 + w11 * q0 c1 v1 := by
            have := hbil 1 (-2) (-1 / 2) (3 / 2)
            have hrew : ∀ c v : ℝ, (1 : ℝ) + (-2) * c + (-1 / 2) * v + (3 / 2) * (c * v) = q0 c v :=
              fun c v => by dsimp [q0]; ring
            rw [hrew, hrew, hrew, hrew, hrew] at this; exact this
          have hq1_comb : q1 z.1 z.2 = w00 * q1 c0 v0 + w01 * q1 c0 v1 + w10 * q1 c1 v0 + w11 * q1 c1 v1 := by
            have := hbil 0 1 (1 / 2) (-3 / 2)
            have hrew : ∀ c v : ℝ, (0 : ℝ) + 1 * c + (1 / 2) * v + (-3 / 2) * (c * v) = q1 c v :=
              fun c v => by dsimp [q1]; ring
            rw [hrew, hrew, hrew, hrew, hrew] at this; exact this
          have hq2_comb : q2 z.1 z.2 = w00 * q2 c0 v0 + w01 * q2 c0 v1 + w10 * q2 c1 v0 + w11 * q2 c1 v1 := by
            have := hbil 0 1 0 0
            have hrew : ∀ c v : ℝ, (0 : ℝ) + 1 * c + 0 * v + 0 * (c * v) = q2 c v :=
              fun c v => by dsimp [q2]; ring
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
            Real.exp (J1 * divK (q 1) (3 / 10) + J2 * divK (q 2) (3 / 10) - J0 * Real.log (q 0) - J0 * L0) +
            Real.exp (J0 * divK (q 0) (3 / 10) + J2 * divK (q 2) (3 / 10) - J1 * Real.log (q 1) - J1 * L1) +
            Real.exp (J0 * divK (q 0) (3 / 10) + J1 * divK (q 1) (3 / 10) - J2 * Real.log (q 2) - J2 * L2)
          have hconv3 := mode3_cost_convex (u0 := J0 * L0) (u1 := J1 * L1) (u2 := J2 * L2) hJ0R hJ1R hJ2R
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
        set Ctot : ℝ := (J0 * C0 + J1 * C1' + J2 * C2 + C1) / (1 + J0 + J1 + J2)
        have hCtot_pos : 0 < Ctot := div_pos (by nlinarith only [hJ0R, hC0, hJ1R, hC1', hJ2R, hC2, hC1]) (by linarith only [hJ0R, hJ1R, hJ2R])
        refine ⟨Ctot, hCtot_pos, fun N c hsym W X0 k hW2 hX0W hA hX0f hin => ?_⟩
        have hDstar : ∀ (h : Fin 3 → ℕ) (X' : Finset (Fin N)) (Y' : Fin 3 → Finset (Fin N)),
            MultiWalk c (Finset.univ : Finset (Fin 3)) X0 (fun _ => W) h X' Y' →
            J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
              J2 * Real.log ((Y' 2).card : ℝ) +
              (J0 * L0 * (h 0 : ℝ) + J1 * L1 * (h 1 : ℝ) + J2 * L2 * (h 2 : ℝ)) ≤
              (1 + J0 + J1 + J2) * H3 * (k : ℝ) + (J0 * C0 + J1 * C1' + J2 * C2) := by
          intro h X' Y' hw
          have hinv := hw.invariants (fun _ _ => hX0W)
          have hA0_raw := hw.avoids_terminal hsym (fun _ _ => hX0W) (Finset.mem_univ (0 : Fin 3)) hA
          have hA1_raw := hw.avoids_terminal hsym (fun _ _ => hX0W) (Finset.mem_univ (1 : Fin 3)) hA
          have hA2_raw := hw.avoids_terminal hsym (fun _ _ => hX0W) (Finset.mem_univ (2 : Fin 3)) hA
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hA0_raw hA1_raw hA2_raw
          have hY0ne : (Y' 0).Nonempty := (hinv.2.2.1 0 (Finset.mem_univ _)).2.2
          have hY1ne : (Y' 1).Nonempty := (hinv.2.2.1 1 (Finset.mem_univ _)).2.2
          have hY2ne : (Y' 2).Nonempty := (hinv.2.2.1 2 (Finset.mem_univ _)).2.2
          let σ0 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
          have hAY0 : Avoids (fun u v => σ0 (c u v)) (Y' 0) ![k, k, k - h 0] := by
            have hr := hA0_raw.1.recolor σ0
            have hkeq : (fun i : Fin 3 => Function.update (![k, k, k] : Fin 3 → ℕ) 0 (k - h 0) (σ0.symm i)) = ![k, k, k - h 0] :=
              fin3_eq_of_012 (by rw [show σ0.symm 0 = 2 by decide]; simp)
                (by rw [show σ0.symm 1 = 1 by decide]; simp)
                (by rw [show σ0.symm 2 = 0 by decide]; simp)
            rwa [hkeq] at hr
          have hY0bd := hh2_run0 (fun u v => σ0 (c u v)) (fun u v => congrArg σ0 (hsym u v)) (Y' 0) k (k - h 0) hY0ne hAY0
          let σ1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
          have hAY1 : Avoids (fun u v => σ1 (c u v)) (Y' 1) ![k, k, k - h 1] := by
            have hr := hA1_raw.1.recolor σ1
            have hkeq : (fun i : Fin 3 => Function.update (![k, k, k] : Fin 3 → ℕ) 1 (k - h 1) (σ1.symm i)) = ![k, k, k - h 1] :=
              fin3_eq_of_012 (by rw [show σ1.symm 0 = 0 by decide]; simp)
                (by rw [show σ1.symm 1 = 2 by decide]; simp)
                (by rw [show σ1.symm 2 = 1 by decide]; simp)
            rwa [hkeq] at hr
          have hY1bd := hh2_run1 (fun u v => σ1 (c u v)) (fun u v => congrArg σ1 (hsym u v)) (Y' 1) k (k - h 1) hY1ne hAY1
          have hAY2 : Avoids c (Y' 2) ![k, k, k - h 2] := by
            have hkeq : Function.update (![k, k, k] : Fin 3 → ℕ) 2 (k - h 2) = ![k, k, k - h 2] :=
              fin3_eq_of_012 (by simp) (by simp) (by simp)
            have hA2 := hA2_raw.1
            rwa [hkeq] at hA2
          have hY2bd := hh2_run2 c hsym (Y' 2) k (k - h 2) hY2ne hAY2
          have hs0 : ((k - h 0 : ℕ) : ℝ) = (k : ℝ) - (h 0 : ℝ) := by rw [Nat.cast_sub (by omega : h 0 ≤ k)]
          have hs1 : ((k - h 1 : ℕ) : ℝ) = (k : ℝ) - (h 1 : ℝ) := by rw [Nat.cast_sub (by omega : h 1 ≤ k)]
          have hs2 : ((k - h 2 : ℕ) : ℝ) = (k : ℝ) - (h 2 : ℝ) := by rw [Nat.cast_sub (by omega : h 2 ≤ k)]
          rw [hs0] at hY0bd; rw [hs1] at hY1bd; rw [hs2] at hY2bd
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hm0 := mul_le_mul_of_nonneg_left hY0bd (le_of_lt hJ0R)
          have hm1 := mul_le_mul_of_nonneg_left hY1bd (le_of_lt hJ1R)
          have hm2 := mul_le_mul_of_nonneg_left hY2bd (le_of_lt hJ2R)
          nlinarith only [hm0, hm1, hm2, hk_nn, hRR, hR_eq]
        have hmain := hrun c hsym W X0 hW2 hX0W hX0f hin
          ((1 + J0 + J1 + J2) * H3 * (k : ℝ) + (J0 * C0 + J1 * C1' + J2 * C2)) hDstar
        have hden : 0 < 1 + J0 + J1 + J2 := by linarith only [hJ0R, hJ1R, hJ2R]
        have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hden)
        have hlhs : (1 + J0 + J1 + J2) * Real.log (W.card : ℝ) / (1 + J0 + J1 + J2) = Real.log (W.card : ℝ) := by
          field_simp [ne_of_gt hden]
        have hrhs : ((1 + J0 + J1 + J2) * H3 * (k : ℝ) + (J0 * C0 + J1 * C1' + J2 * C2) + C1) / (1 + J0 + J1 + J2) =
            H3 * (k : ℝ) + Ctot := by
          dsimp [Ctot]; field_simp [ne_of_gt hden]; ring
        linarith only [hdiv, hlhs, hrhs]
      · have hm3f : (cell.mode == 3) = false := beq_false_of_ne hm3
        simp [hm3f] at hchk

private lemma checkH3CellChunk_sound {lines : List (ℤ × ℤ)} {H3N c0N c1N cD : ℤ}
    (hprev : ∀ i (hi : i < lines.length), H2Bound ((lines[i]).1 / DP) ((lines[i]).2 / DP))
    (hcD : 0 < cD) (hc0 : 0 ≤ c0N) (hc01 : c0N < c1N) (hc1_third : 3 * c1N ≤ cD) :
    ∀ (cells : List H3Cell) (curN curD endN endD : ℤ),
      0 < curD → 0 < endD → cells ≠ [] →
      checkH3CellChunk lines H3N c0N c1N cD curN curD endN endD cells = true →
      DiagRegionBound ((H3N : ℝ) / DP)
        (Set.Icc ((c0N : ℝ) / cD) ((c1N : ℝ) / cD) ×ˢ Set.Icc ((curN : ℝ) / curD) ((endN : ℝ) / endD))
  | [], _, _, _, _, _, _, hne, _ => absurd rfl hne
  | [cell], curN, curD, endN, endD, hcurD, hendD, _, hchk => by
    simp only [checkH3CellChunk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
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
    exact checkH3Cell_sound hprev hcD hc0 hc01 hc1_third hvD hv0 hv01 hv1 hcell
  | cell :: nxt :: rest, curN, curD, endN, endD, hcurD, hendD, _, hchk => by
    rw [checkH3CellChunk] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hvD, hv0⟩, hv01⟩, hv1⟩, heq0⟩, hcell⟩, hrest⟩
    have hcur_eq : (curN : ℝ) / curD = (cell.v0N : ℝ) / cell.vD := by
      rw [div_eq_div_iff (by exact_mod_cast ne_of_gt hcurD) (by exact_mod_cast ne_of_gt hvD)]
      have : (cell.v0N : ℝ) * curD = (curN : ℝ) * cell.vD := by exact_mod_cast heq0
      linarith only [this]
    have h1 := checkH3Cell_sound hprev hcD hc0 hc01 hc1_third hvD hv0 hv01 hv1 hcell
    have h2 := checkH3CellChunk_sound hprev hcD hc0 hc01 hc1_third (nxt :: rest) cell.v1N cell.vD endN endD
      hvD hendD (List.cons_ne_nil _ _) hrest
    have hunion := h1.union h2
    intro f hf
    obtain ⟨C, hC, hrun⟩ := hunion f hf
    refine ⟨C, hC, fun N c hsym W X0 k hW2 hX0W hA hX0f hin => ?_⟩
    apply hrun N c hsym W X0 k hW2 hX0W hA hX0f
    intro v hv
    obtain ⟨z, hz, hd⟩ := hin v hv
    refine ⟨z, ?_, hd⟩
    rcases le_total z.2 ((cell.v1N : ℝ) / cell.vD) with hle | hge
    · exact Or.inl ⟨hz.1, ⟨hcur_eq ▸ hz.2.1, hle⟩⟩
    · exact Or.inr ⟨hz.1, ⟨hge, hz.2.2⟩⟩

private lemma H3StripCovered_c1_le {lines : List (ℤ × ℤ)} {H3N : ℤ} :
    ∀ (strips : List H3Strip) (curN curD endN endD : ℤ),
      0 < curD → 0 < endD →
      H3StripCovered lines H3N curN curD endN endD strips →
      curN * endD ≤ endN * curD
  | [], curN, curD, endN, endD, _, _, hcov => le_of_eq hcov
  | sp :: rest, curN, curD, endN, endD, hcurD, hendD, hcov => by
    rcases hcov with ⟨hcD, _, hc01, _, heq0, _, _, hrest⟩
    have hnext := H3StripCovered_c1_le rest sp.c1N sp.cD endN endD hcD hendD hrest
    have h1 : curN * sp.cD < sp.c1N * curD := by nlinarith only [heq0, hc01, hcurD]
    have h2 : (curN * endD) * sp.cD ≤ (endN * curD) * sp.cD := by
      have h1e := mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt hendD)
      have h2c := mul_le_mul_of_nonneg_right hnext (le_of_lt hcurD)
      linarith only [h1e, h2c]
    nlinarith only [h2, hcD]

private lemma H3StripCovered_sound {lines : List (ℤ × ℤ)} {H3N : ℤ}
    (hprev : ∀ i (hi : i < lines.length), H2Bound ((lines[i]).1 / DP) ((lines[i]).2 / DP)) :
    ∀ (strips : List H3Strip) (curN curD endN endD : ℤ),
      0 < curD → 0 < endD → 3 * endN ≤ endD → strips ≠ [] →
      H3StripCovered lines H3N curN curD endN endD strips →
      DiagRegionBound ((H3N : ℝ) / DP)
        (Set.Icc ((curN : ℝ) / curD) ((endN : ℝ) / endD) ×ˢ Set.Icc (0 : ℝ) 1)
  | [], _, _, _, _, _, _, _, hne, _ => absurd rfl hne
  | [sp], curN, curD, endN, endD, hcurD, hendD, hend3, _, hcov => by
    rcases hcov with ⟨hcD, hc0, hc01, _, heq0, hneC, hchkC, heq1⟩
    dsimp only [H3StripCovered] at heq1
    have hc1_third : 3 * sp.c1N ≤ sp.cD := by
      have : (3 * sp.c1N) * endD ≤ sp.cD * endD := by nlinarith only [heq1, hend3, hcD]
      nlinarith only [this, hendD]
    have hcur_eq : (curN : ℝ) / curD = (sp.c0N : ℝ) / sp.cD := by
      rw [div_eq_div_iff (by exact_mod_cast ne_of_gt hcurD) (by exact_mod_cast ne_of_gt hcD)]
      have : (sp.c0N : ℝ) * curD = (curN : ℝ) * sp.cD := by exact_mod_cast heq0
      linarith only [this]
    have hend_eq : (endN : ℝ) / endD = (sp.c1N : ℝ) / sp.cD := by
      rw [div_eq_div_iff (by exact_mod_cast ne_of_gt hendD) (by exact_mod_cast ne_of_gt hcD)]
      have : (sp.c1N : ℝ) * endD = (endN : ℝ) * sp.cD := by exact_mod_cast heq1
      linarith only [this]
    rw [hcur_eq, hend_eq]
    simpa using checkH3CellChunk_sound hprev hcD hc0 hc01 hc1_third sp.cells 0 1 1 1 one_pos one_pos hneC hchkC
  | sp :: nxt :: rest, curN, curD, endN, endD, hcurD, hendD, hend3, _, hcov => by
    rcases hcov with ⟨hcD, hc0, hc01, _, heq0, hneC, hchkC, hrest⟩
    have hsp_le := H3StripCovered_c1_le (nxt :: rest) sp.c1N sp.cD endN endD hcD hendD hrest
    have hc1_third : 3 * sp.c1N ≤ sp.cD := by
      have : (3 * sp.c1N) * endD ≤ sp.cD * endD := by nlinarith only [hsp_le, hend3, hcD]
      nlinarith only [this, hendD]
    have hcur_eq : (curN : ℝ) / curD = (sp.c0N : ℝ) / sp.cD := by
      rw [div_eq_div_iff (by exact_mod_cast ne_of_gt hcurD) (by exact_mod_cast ne_of_gt hcD)]
      have : (sp.c0N : ℝ) * curD = (curN : ℝ) * sp.cD := by exact_mod_cast heq0
      linarith only [this]
    have h1 : DiagRegionBound ((H3N : ℝ) / DP)
        (Set.Icc ((sp.c0N : ℝ) / sp.cD) ((sp.c1N : ℝ) / sp.cD) ×ˢ Set.Icc (0 : ℝ) 1) := by
      simpa using checkH3CellChunk_sound hprev hcD hc0 hc01 hc1_third sp.cells 0 1 1 1 one_pos one_pos hneC hchkC
    have h2 := H3StripCovered_sound hprev (nxt :: rest) sp.c1N sp.cD endN endD
      hcD hendD hend3 (List.cons_ne_nil _ _) hrest
    have hunion := h1.union h2
    intro f hf
    obtain ⟨C, hC, hrun⟩ := hunion f hf
    refine ⟨C, hC, fun N c hsym W X0 k hW2 hX0W hA hX0f hin => ?_⟩
    apply hrun N c hsym W X0 k hW2 hX0W hA hX0f
    intro v hv
    obtain ⟨z, hz, hd⟩ := hin v hv
    refine ⟨z, ?_, hd⟩
    rcases le_total z.1 ((sp.c1N : ℝ) / sp.cD) with hle | hge
    · exact Or.inl ⟨⟨hcur_eq ▸ hz.1.1, hle⟩, hz.2⟩
    · exact Or.inr ⟨⟨hge, hz.1.2⟩, hz.2⟩


private def permOfFin6 : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 0 2
  | 4 => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | 5 => (Equiv.swap 1 2).trans (Equiv.swap 0 1)

private lemma exists_fin6_sorted (d0 d1 d2 : ℕ) :
    ∃ s : Fin 6,
      (![d0, d1, d2] : Fin 3 → ℕ) ((permOfFin6 s).symm 2) ≤
        (![d0, d1, d2] : Fin 3 → ℕ) ((permOfFin6 s).symm 1) ∧
      (![d0, d1, d2] : Fin 3 → ℕ) ((permOfFin6 s).symm 1) ≤
        (![d0, d1, d2] : Fin 3 → ℕ) ((permOfFin6 s).symm 0) := by
  by_cases h01 : d0 ≤ d1
  · by_cases h12 : d1 ≤ d2
    · exact ⟨3, by simp [permOfFin6, Equiv.swap_apply_def, h01, h12]⟩
    · by_cases h02 : d0 ≤ d2
      · exact ⟨4, by simp [permOfFin6, Equiv.swap_apply_def]; omega⟩
      · exact ⟨1, by simp [permOfFin6, Equiv.swap_apply_def]; omega⟩
  · by_cases h21 : d2 ≤ d1
    · exact ⟨0, by change d2 ≤ d1 ∧ d1 ≤ d0; omega⟩
    · by_cases h20 : d2 ≤ d0
      · exact ⟨2, by simp [permOfFin6, Equiv.swap_apply_def]; omega⟩
      · exact ⟨5, by simp [permOfFin6, Equiv.swap_apply_def]; omega⟩

private lemma diag_log_bound_2952200 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (W : Finset (Fin N)) (k : ℕ), 2 ≤ W.card → Avoids c W ![k, k, k] →
          Real.log W.card ≤ ((H3N_CERT : ℝ) / DP) * (k : ℝ) + C := by
  have hreg := H3StripCovered_sound certifiedH2Lines_sound h3DiagStrips 0 1 1 3
    one_pos (by norm_num) (by norm_num) (by simp [h3DiagStrips]) h3DiagStrips_cov
  obtain ⟨C, hC, hrun⟩ := hreg (1 / 6) (by norm_num)
  refine ⟨C, hC, fun N c hsym W k hW2 hA => ?_⟩
  have hW1_pos : (0 : ℝ) < (W.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW2
    linarith only [this]
  let Xs : Fin 6 → Finset (Fin N) := fun s =>
    W.filter fun v =>
      (colorNbhd c W ((permOfFin6 s).symm 2) v).card ≤ (colorNbhd c W ((permOfFin6 s).symm 1) v).card ∧
      (colorNbhd c W ((permOfFin6 s).symm 1) v).card ≤ (colorNbhd c W ((permOfFin6 s).symm 0) v).card
  have hWcov : W ⊆ (Finset.univ : Finset (Fin 6)).biUnion Xs := by
    intro v hv
    obtain ⟨s, h1, h2⟩ := exists_fin6_sorted (colorNbhd c W 0 v).card (colorNbhd c W 1 v).card (colorNbhd c W 2 v).card
    have heval : ∀ j : Fin 3, (![(colorNbhd c W 0 v).card, (colorNbhd c W 1 v).card, (colorNbhd c W 2 v).card] : Fin 3 → ℕ) j =
        (colorNbhd c W j v).card := fun j => by fin_cases j <;> rfl
    rw [heval, heval] at h1
    rw [heval, heval] at h2
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr ⟨hv, h1, h2⟩⟩
  have hsum_card : (W.card : ℝ) ≤ ∑ s : Fin 6, ((Xs s).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hWcov) Finset.card_biUnion_le
  have hex_s : ∃ s : Fin 6, (1 / 6 : ℝ) * (W.card : ℝ) ≤ ((Xs s).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ s : Fin 6, ((Xs s).card : ℝ) < ∑ _s : Fin 6, (1 / 6 : ℝ) * (W.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => hall s)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    linarith only [hsum_card, hlt]
  obtain ⟨s, hXs_card⟩ := hex_s
  let σ : Equiv.Perm (Fin 3) := permOfFin6 s
  let c' : Fin N → Fin N → Fin 3 := fun u v => σ (c u v)
  have hsym' : ∀ u v, c' u v = c' v u := fun u v => congrArg σ (hsym u v)
  have hA' : Avoids c' W ![k, k, k] := by
    have hr := hA.recolor σ
    have hkeq : (fun i : Fin 3 => (![k, k, k] : Fin 3 → ℕ) (σ.symm i)) = ![k, k, k] := by
      ext i
      have hconst : ∀ j : Fin 3, (![k, k, k] : Fin 3 → ℕ) j = k := fun j => by fin_cases j <;> rfl
      rw [hconst (σ.symm i), hconst i]
    rwa [hkeq] at hr
  refine hrun N c' hsym' W (Xs s) k hW2 (Finset.filter_subset _ _) hA' hXs_card fun v hv => ?_
  have hfv := Finset.mem_filter.mp hv
  have hvW : v ∈ W := hfv.1
  have hd21 : (colorNbhd c' W 2 v).card ≤ (colorNbhd c' W 1 v).card := by
    dsimp [c']; rw [colorNbhd_recolor, colorNbhd_recolor]; exact hfv.2.1
  have hd10 : (colorNbhd c' W 1 v).card ≤ (colorNbhd c' W 0 v).card := by
    dsimp [c']; rw [colorNbhd_recolor, colorNbhd_recolor]; exact hfv.2.2
  have hsum_deg := sum_card_colorNbhd c' W hvW
  rw [Fin.sum_univ_three] at hsum_deg
  have hsumR : ((colorNbhd c' W 0 v).card : ℝ) + ((colorNbhd c' W 1 v).card : ℝ) +
      ((colorNbhd c' W 2 v).card : ℝ) = (W.card : ℝ) - 1 := by
    have h1 : (W.card : ℝ) = ((W.card - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ W.card), Nat.cast_one]; ring
    have h2 : ((colorNbhd c' W 0 v).card : ℝ) + ((colorNbhd c' W 1 v).card : ℝ) +
        ((colorNbhd c' W 2 v).card : ℝ) = ((W.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsum_deg
    linarith only [h1, h2]
  have hd21R : ((colorNbhd c' W 2 v).card : ℝ) ≤ ((colorNbhd c' W 1 v).card : ℝ) := by exact_mod_cast hd21
  have hd10R : ((colorNbhd c' W 1 v).card : ℝ) ≤ ((colorNbhd c' W 0 v).card : ℝ) := by exact_mod_cast hd10
  set p2 : ℝ := ((colorNbhd c' W 2 v).card : ℝ) / ((W.card : ℝ) - 1)
  set p1 : ℝ := ((colorNbhd c' W 1 v).card : ℝ) / ((W.card : ℝ) - 1)
  have hp2_0 : 0 ≤ p2 := by dsimp [p2]; positivity
  have hp2_3 : p2 ≤ 1 / 3 := by
    dsimp [p2]; rw [div_le_div_iff₀ hW1_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [hsumR, hd21R, hd10R]
  have hp2W : p2 * ((W.card : ℝ) - 1) = ((colorNbhd c' W 2 v).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hW1_pos)
  have hp1W : p1 * ((W.card : ℝ) - 1) = ((colorNbhd c' W 1 v).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hW1_pos)
  by_cases heq3 : p2 = 1 / 3
  · refine ⟨(1 / 3, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, ?_, ?_⟩
    · have h1 : ((colorNbhd c' W 2 v).card : ℝ) = (1 / 3 : ℝ) * ((W.card : ℝ) - 1) := by rw [← hp2W, heq3]
      linarith only [h1, hsumR, hd21R, hd10R]
    · have h1 : ((colorNbhd c' W 2 v).card : ℝ) = (1 / 3 : ℝ) * ((W.card : ℝ) - 1) := by rw [← hp2W, heq3]
      linarith only [h1, hsumR, hd21R, hd10R]
    · rw [← hp2W, heq3]
  · have hp2_lt : p2 < 1 / 3 := lt_of_le_of_ne hp2_3 heq3
    have hden_pos : 0 < (1 - 3 * p2) / 2 := by linarith only [hp2_lt]
    set vc : ℝ := (p1 - p2) / ((1 - 3 * p2) / 2)
    have hp2_le_p1 : p2 ≤ p1 := div_le_div_of_nonneg_right hd21R (le_of_lt hW1_pos)
    have h2p1_le : 2 * p1 ≤ 1 - p2 := by
      have hsum_p : ((colorNbhd c' W 0 v).card : ℝ) / ((W.card : ℝ) - 1) + p1 + p2 = 1 := by
        dsimp [p1, p2]; rw [← add_div, ← add_div, hsumR, div_self (ne_of_gt hW1_pos)]
      have hp10 : p1 ≤ ((colorNbhd c' W 0 v).card : ℝ) / ((W.card : ℝ) - 1) :=
        div_le_div_of_nonneg_right hd10R (le_of_lt hW1_pos)
      linarith only [hsum_p, hp10]
    have hvc_0 : 0 ≤ vc := div_nonneg (by linarith only [hp2_le_p1]) (le_of_lt hden_pos)
    have hvc_1 : vc ≤ 1 := (div_le_one hden_pos).mpr (by linarith only [h2p1_le])
    have hq1_eq : (1 - vc) * p2 + vc * (1 - p2) / 2 = p1 := by
      calc (1 - vc) * p2 + vc * (1 - p2) / 2
          = p2 + vc * ((1 - 3 * p2) / 2) := by ring
        _ = p2 + (p1 - p2) := by rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)]
        _ = p1 := by ring
    have hq0_eq : 1 - 2 * p2 - vc / 2 + 3 * p2 * vc / 2 = 1 - p1 - p2 := by
      linarith only [hq1_eq]
    refine ⟨(p2, vc), ⟨⟨by simpa using hp2_0, by simpa using hp2_3⟩, ⟨hvc_0, hvc_1⟩⟩, ?_, ?_, ?_⟩
    · rw [hq0_eq]
      have hrew : (1 - p1 - p2) * ((W.card : ℝ) - 1) =
          ((W.card : ℝ) - 1) - p1 * ((W.card : ℝ) - 1) - p2 * ((W.card : ℝ) - 1) := by ring
      linarith only [hrew, hp1W, hp2W, hsumR]
    · rw [hq1_eq, hp1W]
    · exact hp2W.symm

private theorem exp_295225_lt_383_20 :
    Real.exp ((2952250 : ℝ) / DP) < (383 / 20 : ℝ) := by
  have hDP : (0 : ℤ) < DP := by unfold DP; positivity
  have hDE : (0 : ℤ) < DEXP_S := by unfold DEXP_S; positivity
  have hDER : (0 : ℝ) < DEXP_S := by exact_mod_cast hDE
  have hepos : (0 : ℤ) < expLB (-2952250) DP 20 DEXP_S := by decide +kernel
  have hineq : (20 : ℤ) * DEXP_S < 383 * expLB (-2952250) DP 20 DEXP_S := by decide +kernel
  have heposR : (0 : ℝ) < (expLB (-2952250) DP 20 DEXP_S : ℝ) := by exact_mod_cast hepos
  have hle := exp_le_div_expLB 2952250 DP 20 DEXP_S hDP hDE hepos
  have hlt : (DEXP_S : ℝ) / (expLB (-2952250) DP 20 DEXP_S : ℝ) < 383 / 20 := by
    rw [div_lt_div_iff₀ heposR (by norm_num : (0 : ℝ) < 20)]
    have hI : (20 : ℝ) * DEXP_S < 383 * (expLB (-2952250) DP 20 DEXP_S : ℝ) := by exact_mod_cast hineq
    linarith only [hI]
  exact lt_of_le_of_lt hle hlt

public theorem three_color_diagonal_ramsey_383_20 :
    ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → ⌊(383 / 20 : ℝ) ^ k⌋₊ ≤ n →
      ∀ c : Fin n → Fin n → Fin 3, (∀ u v : Fin n, c u v = c v u) →
        ∃ col : Fin 3, ∃ S : Finset (Fin n), S.card = k ∧
          ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = col := by
  obtain ⟨C, hC, hdiag⟩ := diag_log_bound_2952200
  set H3 : ℝ := (H3N_CERT : ℝ) / DP
  set γ : ℝ := (2952250 : ℝ) / DP
  have hH3_lt : H3 < γ := by
    dsimp [H3, γ]; unfold H3N_CERT DP; norm_num
  have hγ_pos : 0 < γ := by dsimp [γ]; unfold DP; norm_num
  have hexp_lt : Real.exp γ < 383 / 20 := exp_295225_lt_383_20
  set q : ℝ := (383 / 20 : ℝ) / Real.exp γ
  have hq_gt1 : 1 < q := (one_lt_div (Real.exp_pos γ)).mpr hexp_lt
  set K1 : ℕ := Nat.ceil (C / (γ - H3)) + 1
  set K2 : ℕ := Nat.ceil (1 / (q - 1)) + 1
  refine ⟨max 2 (max K1 K2), fun k n hk hn c hsym => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hkK1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkK2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hC_lt : H3 * (k : ℝ) + C < γ * (k : ℝ) := by
    have h1 : C / (γ - H3) < (k : ℝ) := by
      have hceil : C / (γ - H3) ≤ (Nat.ceil (C / (γ - H3)) : ℝ) := Nat.le_ceil _
      have hk1R : (Nat.ceil (C / (γ - H3)) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkK1
      linarith only [hceil, hk1R]
    have h2 := (div_lt_iff₀ (sub_pos.mpr hH3_lt)).mp h1
    linarith only [h2]
  have hqpow : (2 : ℝ) ≤ q ^ k := by
    have h1 : 1 / (q - 1) ≤ (k : ℝ) := by
      have hceil : 1 / (q - 1) ≤ (Nat.ceil (1 / (q - 1)) : ℝ) := Nat.le_ceil _
      have hk2R : (Nat.ceil (1 / (q - 1)) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkK2
      linarith only [hceil, hk2R]
    have h2 : 1 ≤ (k : ℝ) * (q - 1) := (div_le_iff₀ (sub_pos.mpr hq_gt1)).mp h1
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (q - 1) ≤ q ^ m := by
      have hq0 : 0 ≤ q := by linarith only [hq_gt1]
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        push_cast
        have hmul := mul_le_mul_of_nonneg_right ih hq0
        rw [← pow_succ] at hmul
        have hsq : (0 : ℝ) ≤ (m : ℝ) * (q - 1) ^ 2 := by positivity
        have hid : (1 + (m : ℝ) * (q - 1)) * q = 1 + ((m : ℝ) + 1) * (q - 1) + (m : ℝ) * (q - 1) ^ 2 := by ring
        linarith only [hmul, hsq, hid]
    linarith only [h2, hbern k]
  have hexp_ge1 : (1 : ℝ) ≤ (Real.exp γ) ^ k :=
    one_le_pow₀ (Real.one_le_exp (le_of_lt hγ_pos))
  have hexp_pow : Real.exp (H3 * (k : ℝ) + C) + 1 < (383 / 20 : ℝ) ^ k := by
    have h1 : Real.exp (H3 * (k : ℝ) + C) < (Real.exp γ) ^ k := by
      rw [← Real.exp_nat_mul, mul_comm (k : ℝ) γ]
      exact Real.exp_lt_exp.mpr hC_lt
    have h2 : 2 * (Real.exp γ) ^ k ≤ (383 / 20 : ℝ) ^ k := by
      have hm := mul_le_mul_of_nonneg_right hqpow (pow_nonneg (le_of_lt (Real.exp_pos γ)) k)
      have hqmul : q ^ k * (Real.exp γ) ^ k = (383 / 20 : ℝ) ^ k := by
        rw [← mul_pow]; dsimp [q]; rw [div_mul_cancel₀ _ (ne_of_gt (Real.exp_pos γ))]
      rwa [hqmul] at hm
    linarith only [h1, h2, hexp_ge1]
  have hn_gt : Real.exp (H3 * (k : ℝ) + C) < (n : ℝ) := by
    have hfl : (383 / 20 : ℝ) ^ k < (⌊(383 / 20 : ℝ) ^ k⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnR : (⌊(383 / 20 : ℝ) ^ k⌋₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hexp_pow, hfl, hnR]
  have hn2 : 2 ≤ n := by
    have h1 : (1 : ℝ) < (n : ℝ) := lt_trans (Real.one_lt_exp_iff.mpr (by
      have hH3_pos : 0 < H3 := by dsimp [H3]; unfold H3N_CERT DP; norm_num
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      nlinarith only [hH3_pos, hk_pos, hC])) hn_gt
    have hn_gt1 : 1 < n := by exact_mod_cast h1
    omega
  by_contra hno
  have hA : Avoids c (Finset.univ : Finset (Fin n)) ![k, k, k] := by
    intro col S _ hcard
    have hcol : (![k, k, k] : Fin 3 → ℕ) col = k := by fin_cases col <;> rfl
    rw [hcol] at hcard
    by_contra hall
    push Not at hall
    exact hno ⟨col, S, hcard, fun u hu v hv hne => hall u hu v hv hne⟩
  have hbd := hdiag n c hsym Finset.univ k (by simpa using hn2) hA
  simp only [Finset.card_univ, Fintype.card_fin] at hbd
  have hlog_lt : H3 * (k : ℝ) + C < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hn_gt
    rwa [Real.log_exp] at h
  linarith only [hbd, hlog_lt]

end ThreeColorDiagonalRamseyImpl
