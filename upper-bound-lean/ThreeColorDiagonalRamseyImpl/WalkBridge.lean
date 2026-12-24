module

public import ThreeColorDiagonalRamseyImpl.Elementary
public import ThreeColorDiagonalRamseyImpl.OneWalk
public import ThreeColorDiagonalRamseyImpl.MultiWalk
public import ThreeColorDiagonalRamseyImpl.SchurTwo
public import ThreeColorDiagonalRamseyImpl.SchurThree
public import ThreeColorDiagonalRamseyImpl.BootProfile

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp


namespace ThreeColorDiagonalRamseyImpl


public theorem Avoids.recolor {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} {W : Finset α} {k : Fin 3 → ℕ}
    (hA : Avoids c W k) (σ : Equiv.Perm (Fin 3)) :
    Avoids (fun u v => σ (c u v)) W (fun i => k (σ.symm i)) := by
  intro i S hS hcard
  obtain ⟨u, hu, v, hv, hne, hcol⟩ := hA (σ.symm i) S hS hcard
  exact ⟨u, hu, v, hv, hne, fun h => hcol (by simpa using congrArg σ.symm h)⟩

public theorem colorNbhd_recolor {α : Type*} [DecidableEq α]
    (c : α → α → Fin 3) (W : Finset α) (σ : Equiv.Perm (Fin 3)) (col : Fin 3) (v : α) :
    colorNbhd (fun u w => σ (c u w)) W col v = colorNbhd c W (σ.symm col) v := by
  ext w
  simp only [colorNbhd, Finset.mem_filter]
  exact ⟨fun ⟨hw, hne, hc⟩ => ⟨hw, hne, by simpa using congrArg σ.symm hc⟩,
         fun ⟨hw, hne, hc⟩ => ⟨hw, hne, by simp [hc]⟩⟩

public theorem avoids_of_fin_embed {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} {W : Finset α} {k : Fin 3 → ℕ}
    (hA : Avoids c W k) :
    let eW : W ≃ Fin W.card := W.equivFin
    let cF : Fin W.card → Fin W.card → Fin 3 := fun i j => c (eW.symm i).1 (eW.symm j).1
    Avoids cF Finset.univ k := by
  intro eW cF i S _ hcard
  let emb : Fin W.card → α := fun idx => (eW.symm idx).1
  have hinj : Function.Injective emb := fun a b h => eW.symm.injective (Subtype.ext h)
  have hsub : S.image emb ⊆ W := by
    intro x hx
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx
    exact (eW.symm idx).2
  have hcard' : (S.image emb).card = k i := by
    rw [Finset.card_image_of_injective S hinj, hcard]
  obtain ⟨u, hu, v, hv, hne, hcol⟩ := hA i (S.image emb) hsub hcard'
  obtain ⟨iu, hiu, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨iv, hiv, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨iu, hiu, iv, hiv, fun h => hne (congrArg emb h), hcol⟩

public theorem MultiWalk.mono_X {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} {I : Finset (Fin 3)}
    {X1 X2 X' : Finset α} {Y Y' : Fin 3 → Finset α} {h : Fin 3 → ℕ}
    (hw : MultiWalk c I X1 Y h X' Y') (hsub : X1 ⊆ X2) :
    ∃ X'', X' ⊆ X'' ∧ MultiWalk c I X2 Y h X'' Y' := by
  induction hw generalizing X2 with
  | @nil X Y hX => exact ⟨X2, hsub, MultiWalk.nil (hX.mono hsub)⟩
  | @step X X' Y Y' h v a hv hX1 hrest ih =>
    have hv2 : v ∈ X2 := hsub hv
    have hsub1 : colorNbhd c X a v ⊆ colorNbhd c X2 a v := Finset.filter_subset_filter _ hsub
    obtain ⟨X'', hX''sub, hw2⟩ := ih hsub1
    exact ⟨X'', hX''sub, MultiWalk.step hv2 (hX1.mono hsub1) hw2⟩


@[expose] public def H2Bound (S A : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ u v, c u v = c v u) →
      ∀ (W : Finset (Fin N)) (k k2 : ℕ), W.Nonempty → Avoids c W ![k, k, k2] →
        Real.log W.card ≤ A * (k : ℝ) + S * (k2 : ℝ) + C

public theorem H2Bound.apply_any {S A : ℝ} (hB : H2Bound S A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (W : Finset α) (k k2 : ℕ), W.Nonempty → Avoids c W ![k, k, k2] →
          Real.log W.card ≤ A * (k : ℝ) + S * (k2 : ℝ) + C := by
  obtain ⟨C, hC, hrun⟩ := hB
  refine ⟨C, hC, fun {α} _ c hsym W k k2 hW hA => ?_⟩
  let eW : W ≃ Fin W.card := W.equivFin
  let cF : Fin W.card → Fin W.card → Fin 3 := fun i j => c (eW.symm i).1 (eW.symm j).1
  have hsymF : ∀ i j, cF i j = cF j i := fun i j => hsym _ _
  have hAF : Avoids cF Finset.univ ![k, k, k2] := avoids_of_fin_embed hA
  have hneF : (Finset.univ : Finset (Fin W.card)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have := hW.card_pos
    have hc : (Finset.univ : Finset (Fin W.card)).card = W.card := Finset.card_fin W.card
    rw [h0, Finset.card_empty] at hc
    omega
  have hres := hrun W.card cF hsymF Finset.univ k k2 hneF hAF
  simpa [Finset.card_fin] using hres

public theorem H2Bound.mono_A {S A A' : ℝ} (hB : H2Bound S A) (hAA : A ≤ A') : H2Bound S A' := by
  obtain ⟨C, hC, hrun⟩ := hB
  refine ⟨C, hC, fun N c hsym W k k2 hW hA => ?_⟩
  have h := hrun N c hsym W k k2 hW hA
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

public theorem H2Bound.chord {Sa Aa Sb Ab L D : ℝ}
    (hBa : H2Bound Sa Aa) (hBb : H2Bound Sb Ab)
    (hSaL : Sa < L) (hLSb : L < Sb)
    (hchord : (Sb - L) * Aa + (L - Sa) * Ab ≤ (Sb - Sa) * D) :
    H2Bound L D := by
  obtain ⟨Ca, hCa, hruna⟩ := hBa
  obtain ⟨Cb, hCb, hrunb⟩ := hBb
  set θ : ℝ := (Sb - L) / (Sb - Sa)
  have hden : 0 < Sb - Sa := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hden
  have h1θ0 : 0 < 1 - θ := by
    have : 1 - θ = (L - Sa) / (Sb - Sa) := by dsimp [θ]; field_simp [ne_of_gt hden]; ring
    rw [this]; exact div_pos (by linarith) hden
  have hS_eq : θ * Sa + (1 - θ) * Sb = L := by dsimp [θ]; field_simp [ne_of_gt hden]; ring
  have hA_le : θ * Aa + (1 - θ) * Ab ≤ D := by
    have hrew : θ * Aa + (1 - θ) * Ab = ((Sb - L) * Aa + (L - Sa) * Ab) / (Sb - Sa) := by
      dsimp [θ]; field_simp [ne_of_gt hden]; ring
    rw [hrew, div_le_iff₀ hden]; linarith
  refine ⟨max Ca Cb, lt_of_lt_of_le hCa (le_max_left _ _), fun N c hsym W k k2 hW hA => ?_⟩
  have ha := hruna N c hsym W k k2 hW hA
  have hb := hrunb N c hsym W k k2 hW hA
  have hcomb : θ * Real.log W.card + (1 - θ) * Real.log W.card ≤
      (θ * Aa + (1 - θ) * Ab) * (k : ℝ) + (θ * Sa + (1 - θ) * Sb) * (k2 : ℝ) +
      (θ * Ca + (1 - θ) * Cb) := by
    have h1 := mul_le_mul_of_nonneg_left ha (le_of_lt hθ0)
    have h2 := mul_le_mul_of_nonneg_left hb (le_of_lt h1θ0)
    linarith
  have hC_le : θ * Ca + (1 - θ) * Cb ≤ max Ca Cb := by
    have h1 : θ * Ca ≤ θ * max Ca Cb := mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hθ0)
    have h2 : (1 - θ) * Cb ≤ (1 - θ) * max Ca Cb := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt h1θ0)
    linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [hS_eq] at hcomb
  nlinarith

public theorem H2Bound.of_direct_sparse {S H s3 : ℝ}
    (hH0 : 0 < H) (hS0 : 0 < S) (hs3_gt : Real.exp (-S) < s3) (hs3_lt : s3 < 1)
    (hsparse : ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (W : Finset (Fin N)) (k k2 : ℕ), 2 ≤ W.card → Avoids c W ![k, k, k2] →
          (∀ v ∈ W, ((colorNbhd c W 2 v).card : ℝ) < s3 * ((W.card : ℝ) - 1)) →
          Real.log W.card ≤ H * (k : ℝ) + S * (k2 : ℝ) + C1) :
    H2Bound S H := by
  obtain ⟨C1, hC1, hrun⟩ := hsparse
  set s3' : ℝ := (Real.exp (-S) + s3) / 2
  have hs3'_gt : Real.exp (-S) < s3' := by dsimp [s3']; linarith
  have hs3'_lt : s3' < s3 := by dsimp [s3']; linarith
  have hs3'_pos : 0 < s3' := lt_trans (Real.exp_pos _) hs3'_gt
  have hgap : 0 < s3 - s3' := sub_pos.mpr hs3'_lt
  set Ncut : ℝ := max 2 (s3 / (s3 - s3'))
  have hNcut_pos : 0 < Ncut := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set C : ℝ := max C1 (Real.log Ncut + 1)
  have hCpos : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨C, hCpos, fun N c hsym W k k2 hW hA => ?_⟩
  revert W
  induction k2 using Nat.strongRecOn with
  | ind k2 ih =>
    intro W hW hA
    by_cases hsmall : (W.card : ℝ) ≤ Ncut
    · have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
      have hlog : Real.log W.card ≤ Real.log Ncut := Real.log_le_log hWpos hsmall
      have hCge : Real.log Ncut + 1 ≤ C := le_max_right _ _
      have hk_nn : 0 ≤ H * (k : ℝ) + S * (k2 : ℝ) := by positivity
      linarith
    · push Not at hsmall
      have hW2 : 2 ≤ W.card := by
        have : (2 : ℝ) < (W.card : ℝ) := lt_of_le_of_lt (le_max_left _ _) hsmall
        exact_mod_cast le_of_lt this
      by_cases hbig : ∃ v ∈ W, s3 * ((W.card : ℝ) - 1) ≤ ((colorNbhd c W 2 v).card : ℝ)
      · obtain ⟨v, hvW, hdeg⟩ := hbig
        have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
        have hs3W : s3' * (W.card : ℝ) ≤ s3 * ((W.card : ℝ) - 1) := by
          have hN : s3 / (s3 - s3') < (W.card : ℝ) := lt_of_le_of_lt (le_max_right _ _) hsmall
          have := (div_lt_iff₀ hgap).mp hN
          linarith
        have hnb_ge : s3' * (W.card : ℝ) ≤ ((colorNbhd c W 2 v).card : ℝ) := le_trans hs3W hdeg
        have hnb_pos : (0 : ℝ) < ((colorNbhd c W 2 v).card : ℝ) :=
          lt_of_lt_of_le (mul_pos hs3'_pos hWpos) hnb_ge
        have hnb_ne : (colorNbhd c W 2 v).Nonempty := Finset.card_pos.mp (by exact_mod_cast hnb_pos)
        have hA2 := avoids_colorNbhd hsym hA hvW 2
        have hk2_ge : 2 ≤ k2 := by
          have := avoids_ge_two hA hW 2; simpa using this
        have hupd : Function.update (![k, k, k2] : Fin 3 → ℕ) 2 ((![k, k, k2] : Fin 3 → ℕ) 2 - 1) =
            ![k, k, k2 - 1] := by
          ext j; fin_cases j <;> simp [Function.update]
        rw [hupd] at hA2
        have hih := ih (k2 - 1) (by omega) (colorNbhd c W 2 v) hnb_ne hA2
        have hlog_step : Real.log W.card - S ≤ Real.log ((colorNbhd c W 2 v).card : ℝ) := by
          have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hWpos)
            (le_trans (mul_le_mul_of_nonneg_right (le_of_lt hs3'_gt) (le_of_lt hWpos)) hnb_ge)
          rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hWpos), Real.log_exp] at hl
          linarith
        have hk2_cast : ((k2 - 1 : ℕ) : ℝ) = (k2 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k2), Nat.cast_one]
        rw [hk2_cast] at hih
        linarith
      · push Not at hbig
        have hbd := hrun N c hsym W k k2 hW2 hA hbig
        have hCge : C1 ≤ C := le_max_left _ _
        linarith

public theorem H2Bound.of_slope_join {S0 A0 S A T H s3 : ℝ}
    (hPrev : H2Bound S0 A0)
    (hT0 : 0 < T) (hTS : T < S) (hSS0 : S < S0)
    (_hA0pos : 0 < A0) (_hH0 : 0 < H) (hApos : 0 < A)
    (hjoin : A0 * (S - T) + H * (S0 - S) ≤ A * (S0 - T))
    (hs3_gt : Real.exp (-S) < s3) (hs3_lt : s3 < 1)
    (hsparse : ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (N : ℕ) (c : Fin N → Fin N → Fin 3), (∀ u v, c u v = c v u) →
        ∀ (W : Finset (Fin N)) (k k2 : ℕ), 2 ≤ W.card → Avoids c W ![k, k, k2] →
          (∀ v ∈ W, ((colorNbhd c W 2 v).card : ℝ) < s3 * ((W.card : ℝ) - 1)) →
          Real.log W.card ≤ H * (k : ℝ) + T * (k2 : ℝ) + C1) :
    H2Bound S A := by
  obtain ⟨C0, hC0, hrun0⟩ := hPrev
  obtain ⟨C1, hC1, hrun1⟩ := hsparse
  set s3' : ℝ := (Real.exp (-S) + s3) / 2
  have hs3'_gt : Real.exp (-S) < s3' := by dsimp [s3']; linarith
  have hs3'_lt : s3' < s3 := by dsimp [s3']; linarith
  have hs3'_pos : 0 < s3' := lt_trans (Real.exp_pos _) hs3'_gt
  have hgap : 0 < s3 - s3' := sub_pos.mpr hs3'_lt
  set Ncut : ℝ := max 2 (s3 / (s3 - s3'))
  set C : ℝ := max (max C0 C1) (Real.log Ncut + 1)
  have hCpos : 0 < C := lt_of_lt_of_le hC0 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC0le : C0 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC1le : C1 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hS0T : 0 < S0 - T := by linarith
  have hS0S : 0 < S0 - S := by linarith
  have hST : 0 < S - T := by linarith
  refine ⟨C, hCpos, fun N c hsym W k k2 hW hA => ?_⟩
  revert W
  induction k2 using Nat.strongRecOn with
  | ind k2 ih =>
    intro W hW hA
    by_cases hsmall : (W.card : ℝ) ≤ Ncut
    · have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
      have hlog : Real.log W.card ≤ Real.log Ncut := Real.log_le_log hWpos hsmall
      have hCge : Real.log Ncut + 1 ≤ C := le_max_right _ _
      have hSpos : 0 < S := lt_trans hT0 hTS
      have hk_nn : 0 ≤ A * (k : ℝ) + S * (k2 : ℝ) := by positivity
      linarith
    · push Not at hsmall
      by_cases hregime : A0 * (k : ℝ) + S0 * (k2 : ℝ) ≤ H * (k : ℝ) + T * (k2 : ℝ)
      ·
        have hprev_bd := hrun0 N c hsym W k k2 hW hA
        have hlin : A0 * (k : ℝ) + S0 * (k2 : ℝ) ≤ A * (k : ℝ) + S * (k2 : ℝ) := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : (S0 - T) * ((A * (k : ℝ) + S * (k2 : ℝ)) - (A0 * (k : ℝ) + S0 * (k2 : ℝ))) =
              (A * (S0 - T) - A0 * (S - T) - H * (S0 - S)) * (k : ℝ) +
              (S0 - S) * ((H * (k : ℝ) + T * (k2 : ℝ)) - (A0 * (k : ℝ) + S0 * (k2 : ℝ))) := by ring
          have h2 : 0 ≤ (S0 - T) * ((A * (k : ℝ) + S * (k2 : ℝ)) - (A0 * (k : ℝ) + S0 * (k2 : ℝ))) := by
            rw [h1]; nlinarith
          nlinarith
        linarith
      ·
        push Not at hregime
        have hW2 : 2 ≤ W.card := by
          have : (2 : ℝ) < (W.card : ℝ) := lt_of_le_of_lt (le_max_left _ _) hsmall
          exact_mod_cast le_of_lt this
        by_cases hbig : ∃ v ∈ W, s3 * ((W.card : ℝ) - 1) ≤ ((colorNbhd c W 2 v).card : ℝ)
        · obtain ⟨v, hvW, hdeg⟩ := hbig
          have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
          have hs3W : s3' * (W.card : ℝ) ≤ s3 * ((W.card : ℝ) - 1) := by
            have hN : s3 / (s3 - s3') < (W.card : ℝ) := lt_of_le_of_lt (le_max_right _ _) hsmall
            have := (div_lt_iff₀ hgap).mp hN
            linarith
          have hnb_ge : s3' * (W.card : ℝ) ≤ ((colorNbhd c W 2 v).card : ℝ) := le_trans hs3W hdeg
          have hnb_pos : (0 : ℝ) < ((colorNbhd c W 2 v).card : ℝ) :=
            lt_of_lt_of_le (mul_pos hs3'_pos hWpos) hnb_ge
          have hnb_ne : (colorNbhd c W 2 v).Nonempty := Finset.card_pos.mp (by exact_mod_cast hnb_pos)
          have hA2 := avoids_colorNbhd hsym hA hvW 2
          have hk2_ge : 2 ≤ k2 := by
            have := avoids_ge_two hA hW 2; simpa using this
          have hupd : Function.update (![k, k, k2] : Fin 3 → ℕ) 2 ((![k, k, k2] : Fin 3 → ℕ) 2 - 1) =
              ![k, k, k2 - 1] := by
            ext j; fin_cases j <;> simp [Function.update]
          rw [hupd] at hA2
          have hih := ih (k2 - 1) (by omega) (colorNbhd c W 2 v) hnb_ne hA2
          have hlog_step : Real.log W.card - S ≤ Real.log ((colorNbhd c W 2 v).card : ℝ) := by
            have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hWpos)
              (le_trans (mul_le_mul_of_nonneg_right (le_of_lt hs3'_gt) (le_of_lt hWpos)) hnb_ge)
            rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hWpos), Real.log_exp] at hl
            linarith
          have hk2_cast : ((k2 - 1 : ℕ) : ℝ) = (k2 : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k2), Nat.cast_one]
          rw [hk2_cast] at hih
          linarith
        · push Not at hbig
          have hbd := hrun1 N c hsym W k k2 hW2 hA hbig
          have hlin : H * (k : ℝ) + T * (k2 : ℝ) ≤ A * (k : ℝ) + S * (k2 : ℝ) := by
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have h1 : (S0 - T) * ((A * (k : ℝ) + S * (k2 : ℝ)) - (H * (k : ℝ) + T * (k2 : ℝ))) =
                (A * (S0 - T) - A0 * (S - T) - H * (S0 - S)) * (k : ℝ) +
                (S - T) * ((A0 * (k : ℝ) + S0 * (k2 : ℝ)) - (H * (k : ℝ) + T * (k2 : ℝ))) := by ring
            have h2 : 0 ≤ (S0 - T) * ((A * (k : ℝ) + S * (k2 : ℝ)) - (H * (k : ℝ) + T * (k2 : ℝ))) := by
              rw [h1]; nlinarith
            nlinarith
          linarith


private lemma abs_pow_le_one_add_pow {x : ℝ} {d D : ℕ} (hd : d ≤ D) :
    |x| ^ d ≤ 1 + |x| ^ D := by
  by_cases h : |x| ≤ 1
  · have := pow_le_one₀ (abs_nonneg x) h (n := d)
    linarith [pow_nonneg (abs_nonneg x) D]
  · push Not at h
    have := pow_le_pow_right₀ (le_of_lt h) hd
    linarith

private lemma schur2Poly_growth {A_v B_v b_v Ccert : ℝ}
    (hA0 : 0 < A_v) (hB0 : 0 < B_v) (hb0 : 0 < b_v) :
    ∃ (dP : ℕ) (AP : ℝ), 0 ≤ AP ∧ ∀ x : Fin 3 → ℝ,
      |Ccert + schur2Poly A_v B_v b_v (x 0) (x 1)| ≤
        AP * (1 + ∑ j ∈ ({0, 1} : Finset (Fin 3)), |x j| ^ dP) := by
  let AP : ℝ := |Ccert| + 2 * A_v + 4 * B_v * (2 * (1 + b_v / 8)) ^ 16
  refine ⟨18, AP, by dsimp [AP]; positivity, fun x => ?_⟩
  have hsumI : ∑ j ∈ ({0, 1} : Finset (Fin 3)), |x j| ^ 18 = |x 0| ^ 18 + |x 1| ^ 18 := by
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  rw [hsumI, schur2Poly_def]
  set M : ℝ := max |x 0| |x 1|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hx0M : |x 0| ≤ M := le_max_left _ _
  have hx1M : |x 1| ≤ M := le_max_right _ _
  have hM18 : M ^ 18 ≤ |x 0| ^ 18 + |x 1| ^ 18 := by
    rcases le_total |x 0| |x 1| with h | h
    · rw [show M = |x 1| from max_eq_right h]; linarith only [pow_nonneg (abs_nonneg (x 0)) 18]
    · rw [show M = |x 0| from max_eq_left h]; linarith only [pow_nonneg (abs_nonneg (x 1)) 18]
  have h1 : |x 0 + x 1| ≤ 2 * (1 + M ^ 18) := by
    have ha : |x 0 + x 1| ≤ 2 * M := le_trans (abs_add_le _ _) (by linarith only [hx0M, hx1M])
    have hb : M ≤ 1 + M ^ 18 := by simpa [abs_of_nonneg hM0] using abs_pow_le_one_add_pow (x := M) (by decide : 1 ≤ 18)
    linarith only [ha, hb]
  have h2 : |(1 + b_v * (x 0 + x 1) / 16) ^ 16 * (x 0 * x 1)| ≤ (2 * (1 + b_v / 8)) ^ 16 * 2 * (1 + M ^ 18) := by
    have hlin : |1 + b_v * (x 0 + x 1) / 16| ≤ (1 + b_v / 8) * (1 + M) := by
      calc |1 + b_v * (x 0 + x 1) / 16|
          ≤ |1| + |b_v * (x 0 + x 1) / 16| := abs_add_le _ _
        _ = 1 + b_v * |x 0 + x 1| / 16 := by
            rw [abs_one, abs_div, abs_mul, abs_of_pos hb0, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        _ ≤ 1 + b_v * (2 * M) / 16 := by
            have ha : |x 0 + x 1| ≤ 2 * M := le_trans (abs_add_le _ _) (by linarith only [hx0M, hx1M])
            nlinarith only [ha, hb0]
        _ ≤ (1 + b_v / 8) * (1 + M) := by nlinarith only [hM0, hb0]
    have h1M16 : (1 + M) ^ 16 ≤ 2 ^ 16 * (1 + M ^ 16) := by
      rcases le_total M 1 with hm | hm
      · have hp : (1 + M) ^ 16 ≤ 2 ^ 16 := pow_le_pow_left₀ (by linarith only [hM0]) (by linarith only [hm]) 16
        have hm16 : 0 ≤ M ^ 16 := pow_nonneg hM0 16
        nlinarith only [hp, hm16, show (0 : ℝ) < 2 ^ 16 by positivity]
      · have hp : (1 + M) ^ 16 ≤ (2 * M) ^ 16 := pow_le_pow_left₀ (by linarith only [hM0]) (by linarith only [hm]) 16
        rw [mul_pow] at hp
        nlinarith only [hp, show (0 : ℝ) < 2 ^ 16 by positivity]
    have hM2 : |x 0 * x 1| ≤ M ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hx0M hx1M (abs_nonneg _) hM0
    have h16_2 : (1 + M ^ 16) * M ^ 2 ≤ 2 * (1 + M ^ 18) := by
      have hM2_le : M ^ 2 ≤ 1 + M ^ 18 := by
        simpa [abs_of_nonneg hM0] using abs_pow_le_one_add_pow (x := M) (by decide : 2 ≤ 18)
      have hprod : M ^ 16 * M ^ 2 = M ^ 18 := by ring
      nlinarith only [hM2_le, hprod]
    calc |(1 + b_v * (x 0 + x 1) / 16) ^ 16 * (x 0 * x 1)|
        = |1 + b_v * (x 0 + x 1) / 16| ^ 16 * |x 0 * x 1| := by rw [abs_mul, abs_pow]
      _ ≤ ((1 + b_v / 8) * (1 + M)) ^ 16 * M ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hlin 16) hM2 (abs_nonneg _) (by positivity)
      _ = (1 + b_v / 8) ^ 16 * ((1 + M) ^ 16 * M ^ 2) := by rw [mul_pow]; ring
      _ ≤ (1 + b_v / 8) ^ 16 * (2 ^ 16 * (1 + M ^ 16) * M ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right h1M16 (sq_nonneg M)
      _ = (2 * (1 + b_v / 8)) ^ 16 * ((1 + M ^ 16) * M ^ 2) := by rw [mul_pow]; ring
      _ ≤ (2 * (1 + b_v / 8)) ^ 16 * (2 * (1 + M ^ 18)) :=
          mul_le_mul_of_nonneg_left h16_2 (by positivity)
      _ = (2 * (1 + b_v / 8)) ^ 16 * 2 * (1 + M ^ 18) := by ring
  have htri : |Ccert + (A_v * (x 0 + x 1) + B_v * (1 + b_v * (x 0 + x 1) / 16) ^ 16 * (x 0 * x 1))| ≤
      |Ccert| + A_v * |x 0 + x 1| + B_v * |(1 + b_v * (x 0 + x 1) / 16) ^ 16 * (x 0 * x 1)| := by
    have hA_eq : |A_v * (x 0 + x 1)| = A_v * |x 0 + x 1| := by rw [abs_mul, abs_of_pos hA0]
    have hB_eq : |B_v * (1 + b_v * (x 0 + x 1) / 16) ^ 16 * (x 0 * x 1)| =
        B_v * |(1 + b_v * (x 0 + x 1) / 16) ^ 16 * (x 0 * x 1)| := by
      rw [mul_assoc, abs_mul, abs_of_pos hB0]
    have ht1 := abs_add_le Ccert (A_v * (x 0 + x 1) + B_v * (1 + b_v * (x 0 + x 1) / 16) ^ 16 * (x 0 * x 1))
    have ht2 := abs_add_le (A_v * (x 0 + x 1)) (B_v * (1 + b_v * (x 0 + x 1) / 16) ^ 16 * (x 0 * x 1))
    linarith only [ht1, ht2, hA_eq, hB_eq]
  have hM18_add : 1 + M ^ 18 ≤ 1 + (|x 0| ^ 18 + |x 1| ^ 18) := by linarith only [hM18]
  have hAP_nn : 0 ≤ 2 * A_v + 4 * B_v * (2 * (1 + b_v / 8)) ^ 16 := by positivity
  have h1s : A_v * |x 0 + x 1| ≤ 2 * A_v * (1 + M ^ 18) := by nlinarith only [hA0, h1]
  have h2s : B_v * |(1 + b_v * (x 0 + x 1) / 16) ^ 16 * (x 0 * x 1)| ≤
      (4 * B_v * (2 * (1 + b_v / 8)) ^ 16) * (1 + M ^ 18) := by
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hB0)
    have hpos_b : 0 ≤ B_v * ((2 * (1 + b_v / 8)) ^ 16 * 2 * (1 + M ^ 18)) := by positivity
    nlinarith only [hmul, hpos_b]
  dsimp [AP]
  nlinarith only [htri, h1s, h2s, hM18_add, hAP_nn, abs_nonneg Ccert,
    pow_nonneg (abs_nonneg (x 0)) 18, pow_nonneg (abs_nonneg (x 1)) 18]

private lemma multi_walk_schur2_core
    {th t_v h_v a0 beta0 A_v B_v b_v Cnet Ccert p0 p1 J0 J1 u0 u1 u2 f d : ℝ}
    (hth0 : 0 < th) (hth1 : th < 1) (ht0 : 0 < t_v) (ht1 : t_v < 1) (hh0 : 0 < h_v)
    (ha0_pos : 0 < a0) (hbeta0_pos : 0 < beta0) (hA0 : 0 < A_v) (hB0 : 0 < B_v) (hb0 : 0 < b_v)
    (hp0_pos : 0 < p0) (hp0u : p0 < 1) (hp1_pos : 0 < p1) (hp1u : p1 < 1)
    (hJ0l : 0 < J0) (hJ1l : 0 < J1) (hf0 : 0 < f) (hd0 : 0 < d)
    (hadm0 : -p0 ≤ (1 - p0) * (-a0)) (hadm1 : -p1 ≤ (1 - p1) * (-a0))
    (hfee_lt : beta0 * Real.exp (J0 * divK p0 (-a0) + J1 * divK p1 (-a0)) < Ccert - Cnet)
    (hpt : ∀ z1 z2 : ℝ,
      Ccert + schur2Poly A_v B_v b_v z1 z2 ≤ Real.exp (z1 + th * z2) + beta0 * Real.exp (-a0 * (z1 + z2)) ∧
      Ccert + schur2Poly A_v B_v b_v z1 z2 ≤ Real.exp (z2 + th * z1) + beta0 * Real.exp (-a0 * (z1 + z2)) ∧
      Ccert + schur2Poly A_v B_v b_v z1 z2 ≤ h_v * Real.exp (t_v * (z1 + z2)) + beta0 * Real.exp (-a0 * (z1 + z2)))
    (hcost :
      Real.exp (J1 * divK p1 th - J0 * Real.log p0 - u0) +
      Real.exp (J0 * divK p0 th - J1 * Real.log p1 - u1) +
      h_v * Real.exp (J0 * divK p0 t_v + J1 * divK p1 t_v - u2) < Cnet) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W X0 : Finset α), W.Nonempty → X0 ⊆ W →
          f * (W.card : ℝ) ≤ (X0.card : ℝ) →
          (∀ v ∈ X0, (p0 + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W 0 v).card : ℝ) ∧
                     (p1 + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W 1 v).card : ℝ)) →
          ∀ Dstar : ℝ,
            (∀ (h : Fin 3 → ℕ) (X' : Finset α) (Y' : Fin 3 → Finset α),
              MultiWalk c ({0, 1} : Finset (Fin 3)) X0 (fun _ => W) h X' Y' →
              J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
                (u0 * (h 0 : ℝ) + u1 * (h 1 : ℝ) + u2 * (h 2 : ℝ)) ≤ Dstar) →
            (1 + J0 + J1) * Real.log (W.card : ℝ) ≤ Dstar + C0 := by
  let I : Finset (Fin 3) := {0, 1}
  have hI : I.Nonempty := ⟨0, by simp [I]⟩
  let pV : Fin 3 → ℝ := ![p0, p1, 1 / 2]
  let JV : Fin 3 → ℝ := ![J0, J1, 1]
  let uV : Fin 3 → ℝ := ![u0, u1, u2]
  let na : Fin 3 → ℕ := fun _ => 1
  let wa : (a : Fin 3) → Fin (na a) → ℝ := fun a _ =>
    match a with | 0 => 1 | 1 => 1 | 2 => h_v
  let ta : (a : Fin 3) → Fin (na a) → Fin 3 → ℝ := fun a _ =>
    match a with
    | 0 => ![1, th, 0]
    | 1 => ![th, 1, 0]
    | 2 => ![t_v, t_v, 0]
  let nb : ℕ := 1
  let wb : Fin nb → ℝ := fun _ => beta0
  let tb : Fin nb → Fin 3 → ℝ := fun _ => ![-a0, -a0, 0]
  let Pfun : (Fin 3 → ℝ) → ℝ := fun x => schur2Poly A_v B_v b_v (x 0) (x 1)
  have hP_gram : ∀ (N : ℕ) (G : Finset (Fin N)) (x : Fin 3 → Fin N → Fin N → ℝ) (μ : Fin N → ℝ),
      (∀ j ∈ I, IsFiniteGram G (x j)) → 0 ≤ ∑ v ∈ G, ∑ i ∈ G, μ v * μ i * Pfun (fun j => x j v i) := by
    intro N G x μ hx
    have hx0 : IsFiniteGram G (x 0) := hx 0 (by simp [I])
    have hx1 : IsFiniteGram G (x 1) := hx 1 (by simp [I])
    have hsumG : IsFiniteGram G (fun v i => x 0 v i + x 1 v i) := isFiniteGram_add hx0 hx1
    have hlinG : IsFiniteGram G (fun v i => 1 + (b_v / 16) * (x 0 v i + x 1 v i)) :=
      isFiniteGram_add (isFiniteGram_one G) (isFiniteGram_const_mul (by positivity) hsumG)
    have hpowG : IsFiniteGram G (fun v i => (1 + (b_v / 16) * (x 0 v i + x 1 v i)) ^ 16) :=
      isFiniteGram_pow hlinG 16
    have hprodG : IsFiniteGram G (fun v i => (1 + (b_v / 16) * (x 0 v i + x 1 v i)) ^ 16 * (x 0 v i * x 1 v i)) :=
      isFiniteGram_mul hpowG (isFiniteGram_mul hx0 hx1)
    have htotG : IsFiniteGram G (fun v i => A_v * (x 0 v i + x 1 v i) +
        B_v * ((1 + (b_v / 16) * (x 0 v i + x 1 v i)) ^ 16 * (x 0 v i * x 1 v i))) :=
      isFiniteGram_add (isFiniteGram_const_mul (le_of_lt hA0) hsumG)
        (isFiniteGram_const_mul (le_of_lt hB0) hprodG)
    have hnn := isFiniteGram_sum_nonneg htotG μ
    refine le_trans hnn (le_of_eq ?_)
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
    dsimp [Pfun]; rw [schur2Poly_def, div_mul_eq_mul_div, ← mul_assoc]
  have hP_growth : ∃ (dP : ℕ) (AP : ℝ), 0 ≤ AP ∧ ∀ x : Fin 3 → ℝ,
      |Ccert + Pfun x| ≤ AP * (1 + ∑ j ∈ I, |x j| ^ dP) :=
    schur2Poly_growth hA0 hB0 hb0
  have hpt_all : ∀ a : Fin 3, ∀ x : Fin 3 → ℝ,
      Ccert + Pfun x ≤ (∑ k : Fin (na a), wa a k * Real.exp (∑ j ∈ I, ta a k j * x j)) +
        (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, tb k j * x j)) := by
    intro a x
    obtain ⟨h0, h1, h2⟩ := hpt (x 0) (x 1)
    have hsumB : ∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, tb k j * x j) = beta0 * Real.exp (-a0 * (x 0 + x 1)) := by
      simp only [nb, Fin.sum_univ_one, wb, tb, I, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      congr 2; simp; ring
    rw [hsumB]
    fin_cases a
    · simp only [na, Fin.sum_univ_one, wa, ta, I, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      simpa [Pfun, one_mul] using h0
    · simp only [na, Fin.sum_univ_one, wa, ta, I, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      have heq : th * x 0 + x 1 = x 1 + th * x 0 := add_comm _ _
      simpa [Pfun, one_mul, heq] using h1
    · simp only [na, Fin.sum_univ_one, wa, ta, I, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      have heq : t_v * x 0 + t_v * x 1 = t_v * (x 0 + x 1) := by ring
      simpa [Pfun, heq] using h2
  have hprice : (∑ a : Fin 3, ∑ k : Fin (na a), wa a k * Real.exp ((∑ j ∈ I, JV j * divK (pV j) (ta a k j)) - uV a)) +
      (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, JV j * divK (pV j) (tb k j))) < Ccert := by
    rw [Fin.sum_univ_three]
    simp only [na, nb, Fin.sum_univ_one, wa, wb, ta, tb, pV, JV, uV, I,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul]
    rw [divK_one hp0_pos, divK_one hp1_pos]
    have he0 : J0 * -Real.log p0 + J1 * divK p1 th - u0 = J1 * divK p1 th - J0 * Real.log p0 - u0 := by ring
    have he1 : J0 * divK p0 th + J1 * -Real.log p1 - u1 = J0 * divK p0 th - J1 * Real.log p1 - u1 := by ring
    rw [he0, he1]
    linarith only [hcost, hfee_lt]
  have hta_box : ∀ a k, ∀ j ∈ I, -pV j / (1 - pV j) ≤ ta a k j ∧ ta a k j ≤ 1 := by
    intro a _ j hj
    have hneg0 : -p0 / (1 - p0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hp0_pos]) (by linarith only [hp0u])
    have hneg1 : -p1 / (1 - p1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hp1_pos]) (by linarith only [hp1u])
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> fin_cases a <;>
      simp only [pV, ta, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      exact ⟨by linarith only [hneg0, hneg1, hth0, ht0], by linarith only [hth1, ht1]⟩
  have htb_box : ∀ k, ∀ j ∈ I, -pV j / (1 - pV j) ≤ tb k j ∧ tb k j ≤ 1 := by
    intro _ j hj
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp only [pV, tb, Matrix.cons_val_zero]
      exact ⟨(div_le_iff₀ (sub_pos.mpr hp0u)).mpr (by linarith only [hadm0]), by linarith only [ha0_pos]⟩
    · simp only [pV, tb, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨(div_le_iff₀ (sub_pos.mpr hp1u)).mpr (by linarith only [hadm1]), by linarith only [ha0_pos]⟩
  obtain ⟨C0, hC0, hmw⟩ := multi_walk_bound hI
    (p := pV) (J := JV) (u := uV)
    (fun j hj => by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hp0_pos
      · exact hp1_pos)
    (fun j hj => by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hp0u
      · exact hp1u)
    (fun j hj => by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hJ0l
      · exact hJ1l)
    (fun a _ => by
      fin_cases a
      · norm_num [wa]
      · norm_num [wa]
      · exact le_of_lt hh0)
    (fun _ => le_of_lt hbeta0_pos)
    hta_box
    (fun a ha _ => by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> rfl)
    htb_box hP_gram hP_growth hpt_all hprice hf0 hd0
  refine ⟨C0, hC0, fun {α} _ c hsym W X0 hW hX0W hX0f hdeg Dstar hDstar => ?_⟩
  have hres := hmw c hsym W X0 hW hX0W hX0f
    (fun v hv j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · dsimp only [pV]; exact (hdeg v hv).1
      · rcases Finset.mem_singleton.mp hj1 with rfl
        dsimp only [pV]; exact (hdeg v hv).2)
    Dstar
    (fun h X' Y' hw => by
      have h1 := hDstar h X' Y' hw
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Fin.sum_univ_three]
      dsimp only [JV, uV]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith only [h1])
  rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at hres
  dsimp only [JV] at hres
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hres
  linarith only [hres]

public theorem multi_walk_schur2 (P : Schur2Params) (strips : List Strip2)
    (hne : strips ≠ []) (hhdr : checkHeader2 P = true)
    (hcov : checkStripChunk2 P P.Slo 1 P.Shi 1 strips = true)
    {p0 p1 J0 J1 u0 u1 u2 f d : ℝ}
    (hp0l : (P.pStarN : ℝ) / P.pStarD < p0) (hp0u : p0 < 1)
    (hp1l : (P.pStarN : ℝ) / P.pStarD < p1) (hp1u : p1 < 1)
    (hJ0l : 0 < J0) (hJ0u : J0 ≤ (P.JStarN : ℝ) / P.JStarD)
    (hJ1l : 0 < J1) (hJ1u : J1 ≤ (P.JStarN : ℝ) / P.JStarD)
    (hf0 : 0 < f) (hd0 : 0 < d)
    (hcost :
      Real.exp (J1 * divK p1 ((P.thN : ℝ) / P.thD) - J0 * Real.log p0 - u0) +
      Real.exp (J0 * divK p0 ((P.thN : ℝ) / P.thD) - J1 * Real.log p1 - u1) +
      ((P.hN : ℝ) / P.hD) * Real.exp (J0 * divK p0 ((P.tN : ℝ) / P.tD) +
        J1 * divK p1 ((P.tN : ℝ) / P.tD) - u2) < (P.CnetN : ℝ) / P.M) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W X0 : Finset α), W.Nonempty → X0 ⊆ W →
          f * (W.card : ℝ) ≤ (X0.card : ℝ) →
          (∀ v ∈ X0, (p0 + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W 0 v).card : ℝ) ∧
                     (p1 + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W 1 v).card : ℝ)) →
          ∀ Dstar : ℝ,
            (∀ (h : Fin 3 → ℕ) (X' : Finset α) (Y' : Fin 3 → Finset α),
              MultiWalk c ({0, 1} : Finset (Fin 3)) X0 (fun _ => W) h X' Y' →
              J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
                (u0 * (h 0 : ℝ) + u1 * (h 1 : ℝ) + u2 * (h 2 : ℝ)) ≤ Dstar) →
            (1 + J0 + J1) * Real.log (W.card : ℝ) ≤ Dstar + C0 := by
  have hsound := schur2_cert_sound P strips hne hhdr hcov
  dsimp only at hsound
  obtain ⟨hparams, hfee, hpt⟩ := hsound
  obtain ⟨hth0, hth1, ht0, ht1, hh0, _, hpS0, _, _, ha0_pos, hbeta0_pos, hA0, hB0, hb0, _, _⟩ := hparams
  obtain ⟨hadm0, hadm1, hfee_lt⟩ := hfee p0 p1 J0 J1 hp0l hp0u hp1l hp1u hJ0l hJ0u hJ1l hJ1u
  exact multi_walk_schur2_core hth0 hth1 ht0 ht1 hh0 ha0_pos hbeta0_pos hA0 hB0 hb0
    (lt_trans hpS0 hp0l) hp0u (lt_trans hpS0 hp1l) hp1u hJ0l hJ1l hf0 hd0 hadm0 hadm1 hfee_lt hpt hcost

private lemma evalSchur3Orbits_gram {N : ℕ} {G : Finset (Fin N)}
    {x : Fin 3 → Fin N → Fin N → ℝ}
    (hx0 : IsFiniteGram G (x 0)) (hx1 : IsFiniteGram G (x 1)) (hx2 : IsFiniteGram G (x 2)) :
    ∀ L : List (ℕ × ℕ × ℕ × ℤ),
      L.all (fun t => decide (0 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 ≤ 7)) = true →
      IsFiniteGram G (fun v i => evalSchur3Orbits (x 0 v i) (x 1 v i) (x 2 v i) L)
  | [], _ => by
      have h0 : IsFiniteGram G (fun _ _ => (0 : ℝ)) := by
        simpa using isFiniteGram_const_mul (le_refl (0 : ℝ)) (isFiniteGram_one G)
      simpa [evalSchur3Orbits_nil] using h0
  | (a, b, c, w) :: rest, hok => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hmon : ∀ a' b' c' : ℕ, IsFiniteGram G (fun v i => (x 0 v i) ^ a' * (x 1 v i) ^ b' * (x 2 v i) ^ c') :=
        fun a' b' c' => isFiniteGram_mul (isFiniteGram_mul (isFiniteGram_pow hx0 a') (isFiniteGram_pow hx1 b'))
          (isFiniteGram_pow hx2 c')
      have horb := isFiniteGram_add
        (isFiniteGram_add (isFiniteGram_add (isFiniteGram_add (isFiniteGram_add
          (hmon a b c) (hmon a c b)) (hmon b a c)) (hmon b c a)) (hmon c a b)) (hmon c b a)
      have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hok.1.1
      have hhead := isFiniteGram_const_mul hwR horb
      have htail := evalSchur3Orbits_gram hx0 hx1 hx2 rest hok.2
      have hsum := isFiniteGram_add hhead htail
      refine hsum.elim fun n hn => hn.elim fun ψ hψ => ⟨n, ψ, fun v hv i hi => ?_⟩
      dsimp only; rw [evalSchur3Orbits_cons]; exact hψ v hv i hi

private lemma evalSchur3Orbits_growth :
    ∀ L : List (ℕ × ℕ × ℕ × ℤ),
      L.all (fun t => decide (0 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 ≤ 7)) = true →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z1 z2 z3 : ℝ,
        |evalSchur3Orbits z1 z2 z3 L| ≤ A * (1 + (|z1| ^ 7 + |z2| ^ 7 + |z3| ^ 7))
  | [], _ => ⟨0, le_rfl, fun _ _ _ => by simp [evalSchur3Orbits_nil]⟩
  | (a, b, c, w) :: rest, hok => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨Ar, hAr, hrest⟩ := evalSchur3Orbits_growth rest hok.2
      have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hok.1.1
      refine ⟨6 * (w : ℝ) + Ar, by positivity, fun z1 z2 z3 => ?_⟩
      rw [evalSchur3Orbits_cons]
      set M : ℝ := max |z1| (max |z2| |z3|)
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
      have hM7 : M ^ 7 ≤ |z1| ^ 7 + |z2| ^ 7 + |z3| ^ 7 := by
        have h1 : |z1| ^ 7 ≤ |z1| ^ 7 + |z2| ^ 7 + |z3| ^ 7 := by
          linarith only [pow_nonneg (abs_nonneg z2) 7, pow_nonneg (abs_nonneg z3) 7]
        have h2 : |z2| ^ 7 ≤ |z1| ^ 7 + |z2| ^ 7 + |z3| ^ 7 := by
          linarith only [pow_nonneg (abs_nonneg z1) 7, pow_nonneg (abs_nonneg z3) 7]
        have h3 : |z3| ^ 7 ≤ |z1| ^ 7 + |z2| ^ 7 + |z3| ^ 7 := by
          linarith only [pow_nonneg (abs_nonneg z1) 7, pow_nonneg (abs_nonneg z2) 7]
        rcases max_choice |z1| (max |z2| |z3|) with hM1 | hM23
        · rw [show M = |z1| from hM1]; exact h1
        · rcases max_choice |z2| |z3| with hM2 | hM3
          · rw [show M = |z2| from hM23.trans hM2]; exact h2
          · rw [show M = |z3| from hM23.trans hM3]; exact h3
      have hmon_le : ∀ a' b' c' : ℕ, a' + b' + c' ≤ 7 →
          |z1 ^ a' * z2 ^ b' * z3 ^ c'| ≤ 1 + (|z1| ^ 7 + |z2| ^ 7 + |z3| ^ 7) := fun a' b' c' hdeg => by
        have h1 : |z1| ≤ M := le_max_left _ _
        have h2 : |z2| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        have h3 : |z3| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
        have hp : |z1 ^ a' * z2 ^ b' * z3 ^ c'| ≤ M ^ (a' + b' + c') := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, pow_add, pow_add]
          exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 a')
            (pow_le_pow_left₀ (abs_nonneg _) h2 b') (by positivity) (by positivity))
            (pow_le_pow_left₀ (abs_nonneg _) h3 c') (by positivity) (by positivity)
        have hd : M ^ (a' + b' + c') ≤ 1 + M ^ 7 := by
          simpa [abs_of_nonneg hM0] using abs_pow_le_one_add_pow (x := M) hdeg
        linarith
      have hd0 : a + b + c ≤ 7 := hok.1.2
      have h6 : |z1 ^ a * z2 ^ b * z3 ^ c + z1 ^ a * z2 ^ c * z3 ^ b +
          z1 ^ b * z2 ^ a * z3 ^ c + z1 ^ b * z2 ^ c * z3 ^ a +
          z1 ^ c * z2 ^ a * z3 ^ b + z1 ^ c * z2 ^ b * z3 ^ a| ≤
          6 * (1 + (|z1| ^ 7 + |z2| ^ 7 + |z3| ^ 7)) := by
        have t1 := hmon_le a b c (by omega)
        have t2 := hmon_le a c b (by omega)
        have t3 := hmon_le b a c (by omega)
        have t4 := hmon_le b c a (by omega)
        have t5 := hmon_le c a b (by omega)
        have t6 := hmon_le c b a (by omega)
        have hta := abs_add_le (z1 ^ a * z2 ^ b * z3 ^ c + z1 ^ a * z2 ^ c * z3 ^ b +
          z1 ^ b * z2 ^ a * z3 ^ c + z1 ^ b * z2 ^ c * z3 ^ a +
          z1 ^ c * z2 ^ a * z3 ^ b) (z1 ^ c * z2 ^ b * z3 ^ a)
        have htb := abs_add_le (z1 ^ a * z2 ^ b * z3 ^ c + z1 ^ a * z2 ^ c * z3 ^ b +
          z1 ^ b * z2 ^ a * z3 ^ c + z1 ^ b * z2 ^ c * z3 ^ a) (z1 ^ c * z2 ^ a * z3 ^ b)
        have htc := abs_add_le (z1 ^ a * z2 ^ b * z3 ^ c + z1 ^ a * z2 ^ c * z3 ^ b +
          z1 ^ b * z2 ^ a * z3 ^ c) (z1 ^ b * z2 ^ c * z3 ^ a)
        have htd := abs_add_le (z1 ^ a * z2 ^ b * z3 ^ c + z1 ^ a * z2 ^ c * z3 ^ b) (z1 ^ b * z2 ^ a * z3 ^ c)
        have hte := abs_add_le (z1 ^ a * z2 ^ b * z3 ^ c) (z1 ^ a * z2 ^ c * z3 ^ b)
        linarith
      have htr := abs_add_le ((w : ℝ) * (z1 ^ a * z2 ^ b * z3 ^ c + z1 ^ a * z2 ^ c * z3 ^ b +
        z1 ^ b * z2 ^ a * z3 ^ c + z1 ^ b * z2 ^ c * z3 ^ a +
        z1 ^ c * z2 ^ a * z3 ^ b + z1 ^ c * z2 ^ b * z3 ^ a)) (evalSchur3Orbits z1 z2 z3 rest)
      rw [abs_mul, abs_of_nonneg hwR] at htr
      have hr := hrest z1 z2 z3
      nlinarith

public theorem multi_walk_schur3
    {p0 p1 p2 J0 J1 J2 u0 u1 u2 f d : ℝ}
    (hp0l : (31 / 200 : ℝ) < p0) (hp0u : p0 < 1)
    (hp1l : (31 / 200 : ℝ) < p1) (hp1u : p1 < 1)
    (hp2l : (31 / 200 : ℝ) < p2) (hp2u : p2 < 1)
    (hJ0l : 0 < J0) (hJ0u : J0 ≤ 19 / 5)
    (hJ1l : 0 < J1) (hJ1u : J1 ≤ 19 / 5)
    (hJ2l : 0 < J2) (hJ2u : J2 ≤ 19 / 5)
    (hf0 : 0 < f) (hd0 : 0 < d)
    (hcost :
      Real.exp (J1 * divK p1 (3 / 10) + J2 * divK p2 (3 / 10) - J0 * Real.log p0 - u0) +
      Real.exp (J0 * divK p0 (3 / 10) + J2 * divK p2 (3 / 10) - J1 * Real.log p1 - u1) +
      Real.exp (J0 * divK p0 (3 / 10) + J1 * divK p1 (3 / 10) - J2 * Real.log p2 - u2) <
      (3581 / 5000 : ℝ)) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {α : Type*} [DecidableEq α] (c : α → α → Fin 3), (∀ x y, c x y = c y x) →
        ∀ (W X0 : Finset α), W.Nonempty → X0 ⊆ W →
          f * (W.card : ℝ) ≤ (X0.card : ℝ) →
          (∀ v ∈ X0, (p0 + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W 0 v).card : ℝ) ∧
                     (p1 + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W 1 v).card : ℝ) ∧
                     (p2 + 2 * d) * (W.card : ℝ) ≤ ((colorNbhd c W 2 v).card : ℝ)) →
          ∀ Dstar : ℝ,
            (∀ (h : Fin 3 → ℕ) (X' : Finset α) (Y' : Fin 3 → Finset α),
              MultiWalk c (Finset.univ : Finset (Fin 3)) X0 (fun _ => W) h X' Y' →
              J0 * Real.log ((Y' 0).card : ℝ) + J1 * Real.log ((Y' 1).card : ℝ) +
                J2 * Real.log ((Y' 2).card : ℝ) +
                (u0 * (h 0 : ℝ) + u1 * (h 1 : ℝ) + u2 * (h 2 : ℝ)) ≤ Dstar) →
            (1 + J0 + J1 + J2) * Real.log (W.card : ℝ) ≤ Dstar + C0 := by
  obtain ⟨hfee, hpt⟩ := schur3_univ_sound
  obtain ⟨⟨hadm0, hadm1, hadm2⟩, hfee_lt⟩ := hfee p0 p1 p2 J0 J1 J2 hp0l hp0u hp1l hp1u hp2l hp2u hJ0l hJ0u hJ1l hJ1u hJ2l hJ2u
  have hp0_pos : 0 < p0 := lt_trans (by norm_num) hp0l
  have hp1_pos : 0 < p1 := lt_trans (by norm_num) hp1l
  have hp2_pos : 0 < p2 := lt_trans (by norm_num) hp2l
  let I : Finset (Fin 3) := Finset.univ
  have hI : I.Nonempty := ⟨0, Finset.mem_univ _⟩
  let pV : Fin 3 → ℝ := ![p0, p1, p2]
  let JV : Fin 3 → ℝ := ![J0, J1, J2]
  let uV : Fin 3 → ℝ := ![u0, u1, u2]
  let na : Fin 3 → ℕ := fun _ => 1
  let wa : (a : Fin 3) → Fin (na a) → ℝ := fun _ _ => 1
  let ta : (a : Fin 3) → Fin (na a) → Fin 3 → ℝ := fun a _ =>
    match a with
    | 0 => ![1, 3 / 10, 3 / 10]
    | 1 => ![3 / 10, 1, 3 / 10]
    | 2 => ![3 / 10, 3 / 10, 1]
  let nb : ℕ := 6
  let wb : Fin nb → ℝ := fun k =>
    match k.val with
    | 0 => 500 / 10000000
    | 1 => 500 / 10000000
    | 2 => 500 / 10000000
    | _ => 1 / 10000000
  let tb : Fin nb → Fin 3 → ℝ := fun k =>
    match k.val with
    | 0 => ![-(9 / 50), 0, 0]
    | 1 => ![0, -(9 / 50), 0]
    | 2 => ![0, 0, -(9 / 50)]
    | 3 => ![-(9 / 50), 69 / 100, 69 / 100]
    | 4 => ![69 / 100, -(9 / 50), 69 / 100]
    | _ => ![69 / 100, 69 / 100, -(9 / 50)]
  let Pfun : (Fin 3 → ℝ) → ℝ := fun x => schur3Poly (x 0) (x 1) (x 2)
  have hP_gram : ∀ (N : ℕ) (G : Finset (Fin N)) (x : Fin 3 → Fin N → Fin N → ℝ) (μ : Fin N → ℝ),
      (∀ j ∈ I, IsFiniteGram G (x j)) → 0 ≤ ∑ v ∈ G, ∑ i ∈ G, μ v * μ i * Pfun (fun j => x j v i) := by
    intro N G x μ hx
    have horbG := evalSchur3Orbits_gram (hx 0 (Finset.mem_univ _)) (hx 1 (Finset.mem_univ _))
      (hx 2 (Finset.mem_univ _)) schur3Orbits schur3Orbits_valid
    have hscG := isFiniteGram_const_mul (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (6 * (10000000000000000 : ℝ))) horbG
    have hnn := isFiniteGram_sum_nonneg hscG μ
    refine le_trans hnn (le_of_eq ?_)
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
    dsimp [Pfun]; rw [schur3Poly_eq_orbits]
  have hP_growth : ∃ (dP : ℕ) (AP : ℝ), 0 ≤ AP ∧ ∀ x : Fin 3 → ℝ,
      |(7169 / 10000 : ℝ) + Pfun x| ≤ AP * (1 + ∑ j ∈ I, |x j| ^ dP) := by
    obtain ⟨A0, hA0, hbd⟩ := evalSchur3Orbits_growth schur3Orbits schur3Orbits_valid
    refine ⟨7, (7169 / 10000 : ℝ) + ((1 : ℝ) / (6 * (10000000000000000 : ℝ))) * A0, by positivity, fun x => ?_⟩
    rw [show ∑ j ∈ I, |x j| ^ 7 = |x 0| ^ 7 + |x 1| ^ 7 + |x 2| ^ 7 from Fin.sum_univ_three _]
    dsimp [Pfun]; rw [schur3Poly_eq_orbits]
    have h1 := abs_add_le (7169 / 10000 : ℝ) (((1 : ℝ) / (6 * (10000000000000000 : ℝ))) * evalSchur3Orbits (x 0) (x 1) (x 2) schur3Orbits)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 7169 / 10000), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ) / (6 * (10000000000000000 : ℝ)))] at h1
    have h2 := hbd (x 0) (x 1) (x 2)
    have hnn : 0 ≤ |x 0| ^ 7 + |x 1| ^ 7 + |x 2| ^ 7 := by positivity
    nlinarith
  have hpt_all : ∀ a : Fin 3, ∀ x : Fin 3 → ℝ,
      (7169 / 10000 : ℝ) + Pfun x ≤ (∑ k : Fin (na a), wa a k * Real.exp (∑ j ∈ I, ta a k j * x j)) +
        (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, tb k j * x j)) := by
    intro a x
    obtain ⟨h0, h1, h2⟩ := hpt (x 0) (x 1) (x 2)
    have hsumB : ∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, tb k j * x j) = schur3Buf (x 0) (x 1) (x 2) := by
      rw [schur3Buf_def]
      simp only [nb, Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
        wb, tb, I, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero]
      rw [show -(9 / 50 : ℝ) * x 0 + 69 / 100 * x 1 + 69 / 100 * x 2 =
            -(9 / 50 : ℝ) * x 0 + (69 / 100 : ℝ) * (x 1 + x 2) by ring,
          show (69 / 100 : ℝ) * x 0 + -(9 / 50 : ℝ) * x 1 + 69 / 100 * x 2 =
            -(9 / 50 : ℝ) * x 1 + (69 / 100 : ℝ) * (x 0 + x 2) by ring,
          show (69 / 100 : ℝ) * x 0 + 69 / 100 * x 1 + -(9 / 50 : ℝ) * x 2 =
            -(9 / 50 : ℝ) * x 2 + (69 / 100 : ℝ) * (x 0 + x 1) by ring,
          Real.exp_add (-(9 / 50 : ℝ) * x 0), Real.exp_add (-(9 / 50 : ℝ) * x 1), Real.exp_add (-(9 / 50 : ℝ) * x 2)]
      ring
    rw [hsumB]
    fin_cases a
    · simp only [na, Fin.sum_univ_one, wa, ta, I, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul]
      have heq : x 0 + 3 / 10 * x 1 + 3 / 10 * x 2 = x 0 + 3 / 10 * (x 1 + x 2) := by ring
      simpa [Pfun, heq] using h0
    · simp only [na, Fin.sum_univ_one, wa, ta, I, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul]
      have heq : 3 / 10 * x 0 + x 1 + 3 / 10 * x 2 = x 1 + 3 / 10 * (x 0 + x 2) := by ring
      simpa [Pfun, heq] using h1
    · simp only [na, Fin.sum_univ_one, wa, ta, I, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul]
      have heq : 3 / 10 * x 0 + 3 / 10 * x 1 + x 2 = x 2 + 3 / 10 * (x 0 + x 1) := by ring
      simpa [Pfun, heq] using h2
  have hprice : (∑ a : Fin 3, ∑ k : Fin (na a), wa a k * Real.exp ((∑ j ∈ I, JV j * divK (pV j) (ta a k j)) - uV a)) +
      (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, JV j * divK (pV j) (tb k j))) < (7169 / 10000 : ℝ) := by
    have hact_eq : (∑ a : Fin 3, ∑ k : Fin (na a), wa a k * Real.exp ((∑ j ∈ I, JV j * divK (pV j) (ta a k j)) - uV a)) =
        Real.exp (J1 * divK p1 (3 / 10) + J2 * divK p2 (3 / 10) - J0 * Real.log p0 - u0) +
        Real.exp (J0 * divK p0 (3 / 10) + J2 * divK p2 (3 / 10) - J1 * Real.log p1 - u1) +
        Real.exp (J0 * divK p0 (3 / 10) + J1 * divK p1 (3 / 10) - J2 * Real.log p2 - u2) := by
      rw [Fin.sum_univ_three]
      simp only [na, Fin.sum_univ_one, wa, ta, pV, JV, uV, I, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul]
      rw [divK_one hp0_pos, divK_one hp1_pos, divK_one hp2_pos]
      congr 1 <;> [congr 1; skip] <;> congr 1 <;> ring
    have hbuf_eq : (∑ k : Fin nb, wb k * Real.exp (∑ j ∈ I, JV j * divK (pV j) (tb k j))) =
        (1 / 10000000 : ℝ) * (
          500 * (Real.exp (J0 * divK p0 (-(9 / 50))) + Real.exp (J1 * divK p1 (-(9 / 50))) + Real.exp (J2 * divK p2 (-(9 / 50)))) +
          Real.exp (J0 * divK p0 (-(9 / 50)) + J1 * divK p1 (69 / 100) + J2 * divK p2 (69 / 100)) +
          Real.exp (J1 * divK p1 (-(9 / 50)) + J0 * divK p0 (69 / 100) + J2 * divK p2 (69 / 100)) +
          Real.exp (J2 * divK p2 (-(9 / 50)) + J0 * divK p0 (69 / 100) + J1 * divK p1 (69 / 100))) := by
      simp only [nb, Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
        wb, tb, pV, JV, I, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [divK_zero p0, divK_zero p1, divK_zero p2]
      simp only [mul_zero, zero_add, add_zero]
      rw [show J0 * divK p0 (69 / 100) + J1 * divK p1 (-(9 / 50)) + J2 * divK p2 (69 / 100) =
            J1 * divK p1 (-(9 / 50)) + J0 * divK p0 (69 / 100) + J2 * divK p2 (69 / 100) by ring,
          show J0 * divK p0 (69 / 100) + J1 * divK p1 (69 / 100) + J2 * divK p2 (-(9 / 50)) =
            J2 * divK p2 (-(9 / 50)) + J0 * divK p0 (69 / 100) + J1 * divK p1 (69 / 100) by ring]
      ring
    rw [hact_eq, hbuf_eq]; linarith only [hcost, hfee_lt]
  have hneg_le : ∀ j : Fin 3, -pV j / (1 - pV j) ≤ -(9 / 50 : ℝ) := by
    intro j; fin_cases j
    · exact (div_le_iff₀ (sub_pos.mpr hp0u)).mpr (by simp [pV]; linarith only [hadm0])
    · exact (div_le_iff₀ (sub_pos.mpr hp1u)).mpr (by simp [pV]; linarith only [hadm1])
    · exact (div_le_iff₀ (sub_pos.mpr hp2u)).mpr (by simp [pV]; linarith only [hadm2])
  have hta_box : ∀ a k, ∀ j ∈ I, -pV j / (1 - pV j) ≤ ta a k j ∧ ta a k j ≤ 1 := by
    intro a _ j _
    have h0 := hneg_le j
    fin_cases a <;> fin_cases j <;>
      dsimp only [ta, pV] at h0 ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 ⊢ <;>
      exact ⟨by linarith only [h0], by norm_num⟩
  have htb_box : ∀ k, ∀ j ∈ I, -pV j / (1 - pV j) ≤ tb k j ∧ tb k j ≤ 1 := by
    intro k j _
    have h0 := hneg_le j
    fin_cases k <;> fin_cases j <;>
      dsimp only [tb, pV] at h0 ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 ⊢ <;>
      exact ⟨by linarith only [h0], by norm_num⟩
  obtain ⟨C0, hC0, hmw⟩ := multi_walk_bound hI
    (p := pV) (J := JV) (u := uV)
    (fun j _ => by fin_cases j <;> simpa [pV])
    (fun j _ => by fin_cases j <;> simpa [pV])
    (fun j _ => by fin_cases j <;> simpa [JV])
    (fun _ _ => by simp [wa])
    (fun k => by fin_cases k <;> simp [wb] <;> norm_num)
    hta_box
    (fun a _ _ => by fin_cases a <;> simp [ta])
    htb_box hP_gram hP_growth hpt_all hprice hf0 hd0
  refine ⟨C0, hC0, fun {α} _ c hsym W X0 hW hX0W hX0f hdeg Dstar hDstar => ?_⟩
  have hres := hmw c hsym W X0 hW hX0W hX0f
    (fun v hv j _ => by
      fin_cases j
      · simpa [pV] using (hdeg v hv).1
      · simpa [pV] using (hdeg v hv).2.1
      · simpa [pV] using (hdeg v hv).2.2)
    Dstar
    (fun h X' Y' hw => by
      have h1 := hDstar h X' Y' hw
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simpa [JV, uV] using h1)
  rw [Fin.sum_univ_three] at hres
  simpa [JV, add_assoc] using hres


public theorem bilinear_corner_comb {c0 c1 v0 v1 p3 v : ℝ}
    (hc0 : c0 < c1) (hv0 : v0 < v1)
    (hp3l : c0 ≤ p3) (hp3u : p3 ≤ c1) (hvl : v0 ≤ v) (hvu : v ≤ v1)
    (f : ℝ → ℝ → ℝ) (haff : ∀ a b : ℝ, f a b = (f 0 0) + (f 1 0 - f 0 0) * a +
      (f 0 1 - f 0 0) * b + (f 1 1 - f 1 0 - f 0 1 + f 0 0) * (a * b)) :
    let α := (p3 - c0) / (c1 - c0)
    let β := (v - v0) / (v1 - v0)
    0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
      f p3 v = (1 - α) * (1 - β) * f c0 v0 + (1 - α) * β * f c0 v1 +
               α * (1 - β) * f c1 v0 + α * β * f c1 v1 := by
  intro α β
  have hcd : 0 < c1 - c0 := sub_pos.mpr hc0
  have hvd : 0 < v1 - v0 := sub_pos.mpr hv0
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hcd)
  have hα1 : α ≤ 1 := (div_le_one hcd).mpr (by linarith)
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hvd)
  have hβ1 : β ≤ 1 := (div_le_one hvd).mpr (by linarith)
  refine ⟨hα0, hα1, hβ0, hβ1, ?_⟩
  have hp3_eq : p3 = (1 - α) * c0 + α * c1 := by dsimp [α]; field_simp [ne_of_gt hcd]; ring
  have hv_eq : v = (1 - β) * v0 + β * v1 := by dsimp [β]; field_simp [ne_of_gt hvd]; ring
  rw [haff p3 v, haff c0 v0, haff c0 v1, haff c1 v0, haff c1 v1, hp3_eq, hv_eq]
  ring

public theorem convexOn_exp_of_convexOn {s : Set ℝ} {g : ℝ → ℝ}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (fun x => Real.exp (g x)) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 : g (a • x + b • y) ≤ a * g x + b * g y := by
    simpa [smul_eq_mul] using hg.2 hx hy ha hb hab
  have h2 := Real.exp_le_exp.mpr h1
  have h3 := convexOn_exp.2 (Set.mem_univ (g x)) (Set.mem_univ (g y)) ha hb hab
  exact le_trans h2 (by simpa [smul_eq_mul] using h3)

public theorem convexOn_neg_log : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun p => -Real.log p) := by
  have hc := StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi
  exact hc.neg

private lemma convex_comb_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith only [ha0, hab]
    rw [ha0, hb1]; linarith only [hy]
  · have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm ha0))
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith only [h1, h2, h3]

private lemma convex_comb_gt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  have := convex_comb_lt ha hb hab (neg_lt_neg hx) (neg_lt_neg hy)
  linarith only [this]

public theorem convex_four_corners_le
    {F : (Fin 3 → ℝ) → ℝ} {C : ℝ} {q00 q01 q10 q11 : Fin 3 → ℝ}
    {w00 w01 w10 w11 : ℝ} (hw00 : 0 ≤ w00) (hw01 : 0 ≤ w01) (hw10 : 0 ≤ w10) (hw11 : 0 ≤ w11)
    (hsum : w00 + w01 + w10 + w11 = 1)
    (hconv : ∀ x y : Fin 3 → ℝ, (∀ j, 0 < x j ∧ x j < 1) → (∀ j, 0 < y j ∧ y j < 1) →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        F (fun j => a * x j + b * y j) ≤ a * F x + b * F y)
    (h00 : ∀ j, 0 < q00 j ∧ q00 j < 1) (h01 : ∀ j, 0 < q01 j ∧ q01 j < 1)
    (h10 : ∀ j, 0 < q10 j ∧ q10 j < 1) (h11 : ∀ j, 0 < q11 j ∧ q11 j < 1)
    (hb00 : F q00 < C) (hb01 : F q01 < C) (hb10 : F q10 < C) (hb11 : F q11 < C) :
    F (fun j => w00 * q00 j + w01 * q01 j + w10 * q10 j + w11 * q11 j) < C := by
  set wa : ℝ := w00 + w01
  set wb : ℝ := w10 + w11
  have hwa : 0 ≤ wa := add_nonneg hw00 hw01
  have hwb : 0 ≤ wb := add_nonneg hw10 hw11
  have hwab : wa + wb = 1 := by dsimp [wa, wb]; linarith only [hsum]
  by_cases hwa0 : wa = 0
  · have hw00z : w00 = 0 := by linarith only [hwa0, hw00, hw01]
    have hw01z : w01 = 0 := by linarith only [hwa0, hw00, hw01]
    have hwb1 : w10 + w11 = 1 := by linarith only [hwa0, hwab]
    have hpt : (fun j => w00 * q00 j + w01 * q01 j + w10 * q10 j + w11 * q11 j) =
        (fun j => w10 * q10 j + w11 * q11 j) := by ext j; rw [hw00z, hw01z]; ring
    rw [hpt]
    exact lt_of_le_of_lt (hconv q10 q11 h10 h11 w10 w11 hw10 hw11 hwb1) (convex_comb_lt hw10 hw11 hwb1 hb10 hb11)
  · by_cases hwb0 : wb = 0
    · have hw10z : w10 = 0 := by linarith only [hwb0, hw10, hw11]
      have hw11z : w11 = 0 := by linarith only [hwb0, hw10, hw11]
      have hwa1 : w00 + w01 = 1 := by linarith only [hwb0, hwab]
      have hpt : (fun j => w00 * q00 j + w01 * q01 j + w10 * q10 j + w11 * q11 j) =
          (fun j => w00 * q00 j + w01 * q01 j) := by ext j; rw [hw10z, hw11z]; ring
      rw [hpt]
      exact lt_of_le_of_lt (hconv q00 q01 h00 h01 w00 w01 hw00 hw01 hwa1) (convex_comb_lt hw00 hw01 hwa1 hb00 hb01)
    · have hwa_pos : 0 < wa := lt_of_le_of_ne hwa (Ne.symm hwa0)
      have hwb_pos : 0 < wb := lt_of_le_of_ne hwb (Ne.symm hwb0)
      let qa : Fin 3 → ℝ := fun j => (w00 / wa) * q00 j + (w01 / wa) * q01 j
      let qb : Fin 3 → ℝ := fun j => (w10 / wb) * q10 j + (w11 / wb) * q11 j
      have hsa : w00 / wa + w01 / wa = 1 := by rw [← add_div, div_self (ne_of_gt hwa_pos)]
      have hsb : w10 / wb + w11 / wb = 1 := by rw [← add_div, div_self (ne_of_gt hwb_pos)]
      have ha1 : 0 ≤ w00 / wa := div_nonneg hw00 (le_of_lt hwa_pos)
      have ha2 : 0 ≤ w01 / wa := div_nonneg hw01 (le_of_lt hwa_pos)
      have hb1 : 0 ≤ w10 / wb := div_nonneg hw10 (le_of_lt hwb_pos)
      have hb2 : 0 ≤ w11 / wb := div_nonneg hw11 (le_of_lt hwb_pos)
      have hqa : ∀ j, 0 < qa j ∧ qa j < 1 := fun j =>
        ⟨convex_comb_gt ha1 ha2 hsa (h00 j).1 (h01 j).1, convex_comb_lt ha1 ha2 hsa (h00 j).2 (h01 j).2⟩
      have hqb : ∀ j, 0 < qb j ∧ qb j < 1 := fun j =>
        ⟨convex_comb_gt hb1 hb2 hsb (h10 j).1 (h11 j).1, convex_comb_lt hb1 hb2 hsb (h10 j).2 (h11 j).2⟩
      have hFa : F qa < C :=
        lt_of_le_of_lt (hconv q00 q01 h00 h01 (w00 / wa) (w01 / wa) ha1 ha2 hsa) (convex_comb_lt ha1 ha2 hsa hb00 hb01)
      have hFb : F qb < C :=
        lt_of_le_of_lt (hconv q10 q11 h10 h11 (w10 / wb) (w11 / wb) hb1 hb2 hsb) (convex_comb_lt hb1 hb2 hsb hb10 hb11)
      have hpt : (fun j => w00 * q00 j + w01 * q01 j + w10 * q10 j + w11 * q11 j) =
          (fun j => wa * qa j + wb * qb j) := by
        ext j; dsimp [qa, qb]; field_simp [ne_of_gt hwa_pos, ne_of_gt hwb_pos]; ring
      rw [hpt]
      exact lt_of_le_of_lt (hconv qa qb hqa hqb wa wb hwa hwb hwab) (convex_comb_lt hwa hwb hwab hFa hFb)

end ThreeColorDiagonalRamseyImpl
