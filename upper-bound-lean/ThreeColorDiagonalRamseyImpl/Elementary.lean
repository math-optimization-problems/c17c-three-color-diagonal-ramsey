module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp


namespace ThreeColorDiagonalRamseyImpl


private lemma nonneg_of_deriv_sign {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0)
    (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x)
    (hneg : ∀ x, x ≤ 0 → f' x ≤ 0) : ∀ x, 0 ≤ f x := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  intro x
  rcases le_total 0 x with hx | hx
  · have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn hdiff.differentiableOn
        fun y hy => by rw [(hd y).deriv]; exact hpos y (le_of_lt (by simpa [interior_Ici] using hy))
    simpa [h0] using hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  · have hanti : AntitoneOn f (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn hdiff.differentiableOn
        fun y hy => by rw [(hd y).deriv]; exact hneg y (le_of_lt (by simpa [interior_Iic] using hy))
    simpa [h0] using hanti hx (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl) hx

private lemma sign_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0)
    (hf' : ∀ x, 0 ≤ f' x) : (∀ x, 0 ≤ x → 0 ≤ f x) ∧ (∀ x, x ≤ 0 → f x ≤ 0) := by
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]; exact hf' x
  exact ⟨fun x hx => by simpa [h0] using hmono hx, fun x hx => by simpa [h0] using hmono hx⟩

public theorem t5_le_exp (s : ℝ) :
    1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 ≤ Real.exp s := by
  let h1 : ℝ → ℝ := fun x => Real.exp x - (1 + x)
  let h2 : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2)
  let h3 : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)
  let h4 : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)
  let h5 : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)
  have hh1 : ∀ x, 0 ≤ h1 x := fun x => by dsimp [h1]; linarith [Real.add_one_le_exp x]
  have hd2 : ∀ x, HasDerivAt h2 (h1 x) x := fun x => by
    have h := (Real.hasDerivAt_exp x).sub
      ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add (((hasDerivAt_pow 2 x).div_const 2))))
    convert h using 1
    · ext y; dsimp [h2]
    · dsimp [h1]; ring
  have ⟨hh2p, hh2n⟩ := sign_of_deriv_nonneg hd2 (by dsimp [h2]; simp) hh1
  have hd3 : ∀ x, HasDerivAt h3 (h2 x) x := fun x => by
    have h := (Real.hasDerivAt_exp x).sub
      (((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 6)))
    convert h using 1
    · ext y; dsimp [h3]
    · dsimp [h2]; ring
  have hh3 : ∀ x, 0 ≤ h3 x := nonneg_of_deriv_sign hd3 (by dsimp [h3]; simp) hh2p hh2n
  have hd4 : ∀ x, HasDerivAt h4 (h3 x) x := fun x => by
    have h := (Real.hasDerivAt_exp x).sub
      ((((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)))
    convert h using 1
    · ext y; dsimp [h4]
    · dsimp [h3]; ring
  have ⟨hh4p, hh4n⟩ := sign_of_deriv_nonneg hd4 (by dsimp [h4]; simp) hh3
  have hd5 : ∀ x, HasDerivAt h5 (h4 x) x := fun x => by
    have h := (Real.hasDerivAt_exp x).sub
      (((((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).add
        ((hasDerivAt_pow 5 x).div_const 120)))
    convert h using 1
    · ext y; dsimp [h5]
    · dsimp [h4]; ring
  have hh5 := nonneg_of_deriv_sign hd5 (by dsimp [h5]; simp) hh4p hh4n s
  dsimp [h5] at hh5
  linarith

@[expose] public def withInt {α : Type*} (z : ℤ) (f : ℤ → α) : α :=
  match z with
  | Int.ofNat 0 => f 0
  | Int.ofNat (n + 1) => f (Int.ofNat (Nat.add n 1))
  | Int.negSucc 0 => f (Int.negSucc 0)
  | Int.negSucc (n + 1) => f (Int.negSucc (Nat.add n 1))

public theorem withInt_eq {α : Type*} (z : ℤ) (f : ℤ → α) : withInt z f = f z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

@[expose] public def expLBSqNat (D : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | _k + 1, 0 => 0
  | k + 1, n + 1 =>
      let y := Nat.add n 1
      expLBSqNat D k (Nat.div (Nat.mul y y) D)

@[expose] public def expLBCore (k : ℕ) (tnum tden D : ℤ) : ℤ :=
  match tnum, tden, D with
  | Int.ofNat (tn + 1), Int.ofNat (td + 1), Int.ofNat (d + 1) =>
      Int.ofNat (expLBSqNat (Nat.add d 1) k
        (Nat.div (Nat.mul (Nat.add tn 1) (Nat.add d 1)) (Nat.add td 1)))
  | _, _, _ => 0

@[expose] public def expLB (num den : ℤ) (k : ℕ) (D : ℤ) : ℤ :=
  withInt (den * ((2 ^ k : ℕ) : ℤ)) fun q =>
  withInt (q * q) fun q2 =>
  withInt (q2 * q) fun q3 =>
  withInt (q3 * q) fun q4 =>
  withInt (q4 * q) fun q5 =>
  withInt (num * num) fun p2 =>
  withInt (p2 * num) fun p3 =>
  withInt (p3 * num) fun p4 =>
  withInt (p4 * num) fun p5 =>
  let tnum := 120 * q5 + 120 * num * q4 + 60 * p2 * q3 + 20 * p3 * q2 + 5 * p4 * q + p5
  let tden := 120 * q5
  expLBCore k tnum tden D

private lemma nat_div_cast_le {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma expLBSqNat_le_pow {D : ℕ} (hD : 0 < D) :
    ∀ (k x : ℕ) (r : ℝ), ((x : ℝ) / (D : ℝ)) ≤ Real.exp r →
      ((expLBSqNat D k x : ℝ) / (D : ℝ)) ≤ Real.exp ((2 ^ k : ℕ) * r)
  | 0, x, r, hxr => by simpa [expLBSqNat] using hxr
  | k + 1, 0, r, _ => by
      simp only [expLBSqNat, Nat.cast_zero, zero_div]
      exact le_of_lt (Real.exp_pos _)
  | k + 1, n + 1, r, hxr => by
      have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      set y : ℕ := Nat.add n 1
      have hstep : (((Nat.div (Nat.mul y y) D : ℕ) : ℝ) / (D : ℝ)) ≤ Real.exp (2 * r) := by
        have h1 : ((Nat.div (Nat.mul y y) D : ℕ) : ℝ) ≤ ((Nat.mul y y : ℕ) : ℝ) / (D : ℝ) :=
          nat_div_cast_le hD
        have h2 : (((Nat.div (Nat.mul y y) D : ℕ) : ℝ) / (D : ℝ)) ≤ ((y : ℝ) / (D : ℝ)) ^ 2 := by
          rw [div_le_iff₀ hDR]
          have hmulR : ((Nat.mul y y : ℕ) : ℝ) = (y : ℝ) ^ 2 := by
            change ((y * y : ℕ) : ℝ) = (y : ℝ) ^ 2; push_cast; ring
          calc ((Nat.div (Nat.mul y y) D : ℕ) : ℝ) ≤ ((Nat.mul y y : ℕ) : ℝ) / (D : ℝ) := h1
            _ = ((y : ℝ) / (D : ℝ)) ^ 2 * (D : ℝ) := by rw [hmulR]; field_simp [ne_of_gt hDR]
        have hyR : 0 ≤ (y : ℝ) / (D : ℝ) := by positivity
        have hyr : (y : ℝ) / (D : ℝ) ≤ Real.exp r := hxr
        calc (((Nat.div (Nat.mul y y) D : ℕ) : ℝ) / (D : ℝ))
            ≤ ((y : ℝ) / (D : ℝ)) ^ 2 := h2
          _ ≤ (Real.exp r) ^ 2 := pow_le_pow_left₀ hyR hyr 2
          _ = Real.exp (2 * r) := by rw [sq, ← Real.exp_add]; ring_nf
      have hrec := expLBSqNat_le_pow hD k (Nat.div (Nat.mul y y) D) (2 * r) hstep
      rw [expLBSqNat]
      have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) * r = ((2 ^ k : ℕ) : ℝ) * (2 * r) := by
        rw [pow_succ]; push_cast; ring
      rw [hpow]; exact hrec

public theorem expLB_nonneg (num den : ℤ) (k : ℕ) (D : ℤ) (_hden : 0 < den) (_hD : 0 < D) :
    0 ≤ expLB num den k D := by
  unfold expLB expLBCore; simp only [withInt_eq]
  split
  · exact Int.natCast_nonneg _
  · exact le_rfl

public theorem expLB_div_le_exp (num den : ℤ) (k : ℕ) (D : ℤ) (hden : 0 < den) (hD : 0 < D) :
    (expLB num den k D : ℝ) / (D : ℝ) ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  unfold expLB; simp only [withInt_eq]
  set q : ℤ := den * ((2 ^ k : ℕ) : ℤ)
  have hq : 0 < q := mul_pos hden (by positivity)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set tnum : ℤ := 120 * (q * q * q * q * q) + 120 * num * (q * q * q * q) +
      60 * (num * num) * (q * q * q) + 20 * (num * num * num) * (q * q) +
      5 * (num * num * num * num) * q + num * num * num * num * num
  set tden : ℤ := 120 * (q * q * q * q * q)
  have htden : 0 < tden := by dsimp [tden]; positivity
  have hD_pos_nat : ∃ d : ℕ, D = Int.ofNat (d + 1) := by
    cases D with
    | ofNat m =>
        cases m with
        | zero => exfalso; exact absurd hD (by decide)
        | succ d => exact ⟨d, rfl⟩
    | negSucc m => exfalso; exact absurd hD (by omega)
  have htd_pos_nat : ∃ td : ℕ, tden = Int.ofNat (td + 1) := by
    cases h : tden with
    | ofNat m =>
        cases m with
        | zero => exfalso; rw [h] at htden; exact absurd htden (by decide)
        | succ td => exact ⟨td, rfl⟩
    | negSucc m => exfalso; rw [h] at htden; omega
  obtain ⟨d, hd⟩ := hD_pos_nat
  obtain ⟨td, htd⟩ := htd_pos_nat
  cases htn : tnum with
  | negSucc a =>
      have h0 : expLBCore k (Int.negSucc a) tden D = 0 := rfl
      rw [h0, Int.cast_zero, zero_div]; exact le_of_lt (Real.exp_pos _)
  | ofNat m =>
      cases m with
      | zero =>
          have h0 : expLBCore k (Int.ofNat 0) tden D = 0 := rfl
          rw [h0, Int.cast_zero, zero_div]; exact le_of_lt (Real.exp_pos _)
      | succ tn =>
          have hmatch : expLBCore k (Int.ofNat (tn + 1)) tden D =
              Int.ofNat (expLBSqNat (d + 1) k (((tn + 1) * (d + 1)) / (td + 1))) := by
            rw [htd, hd]; rfl
          rw [hmatch]
          have hd_cast : (D : ℝ) = ((d + 1 : ℕ) : ℝ) := by rw [hd]; norm_cast
          have htd_cast : (tden : ℝ) = ((td + 1 : ℕ) : ℝ) := by rw [htd]; norm_cast
          have htn_cast : (tnum : ℝ) = ((tn + 1 : ℕ) : ℝ) := by rw [htn]; norm_cast
          set s : ℝ := (num : ℝ) / (q : ℝ)
          have hinit : ((((tn + 1) * (d + 1) / (td + 1) : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ Real.exp s := by
            have h1 : (((tn + 1) * (d + 1) / (td + 1) : ℕ) : ℝ) ≤ (((tn + 1) * (d + 1) : ℕ) : ℝ) / ((td + 1 : ℕ) : ℝ) :=
              nat_div_cast_le (Nat.succ_pos td)
            have h2 : ((((tn + 1) * (d + 1) / (td + 1) : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ (tnum : ℝ) / (tden : ℝ) := by
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ)), htn_cast, htd_cast]
              calc (((tn + 1) * (d + 1) / (td + 1) : ℕ) : ℝ)
                  ≤ (((tn + 1) * (d + 1) : ℕ) : ℝ) / ((td + 1 : ℕ) : ℝ) := h1
                _ = ((tn + 1 : ℕ) : ℝ) / ((td + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) := by push_cast; ring
            have h3 : (tnum : ℝ) / (tden : ℝ) =
                1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 := by
              dsimp [tnum, tden, s]
              push_cast
              have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
              field_simp [hqne]
              ring
            exact le_trans h2 (h3 ▸ t5_le_exp s)
          have hpow := expLBSqNat_le_pow (Nat.succ_pos d) k (((tn + 1) * (d + 1)) / (td + 1)) s hinit
          rw [hd_cast]
          have hcast_lhs : ((Int.ofNat (expLBSqNat (d + 1) k (((tn + 1) * (d + 1)) / (td + 1))) : ℤ) : ℝ) =
              ((expLBSqNat (d + 1) k (((tn + 1) * (d + 1)) / (td + 1)) : ℕ) : ℝ) := by norm_cast
          rw [hcast_lhs]
          have harg : ((2 ^ k : ℕ) : ℝ) * s = (num : ℝ) / (den : ℝ) := by
            dsimp [s, q]; push_cast
            have h2ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [h2ne, ne_of_gt hdenR]
          rwa [harg] at hpow

public theorem exp_le_div_expLB (num den : ℤ) (k : ℕ) (D : ℤ)
    (hden : 0 < den) (hD : 0 < D) (hpos : 0 < expLB (-num) den k D) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ (D : ℝ) / (expLB (-num) den k D : ℝ) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpR : (0 : ℝ) < (expLB (-num) den k D : ℝ) := by exact_mod_cast hpos
  have hlb := expLB_div_le_exp (-num) den k D hden hD
  have hneg : ((-num : ℤ) : ℝ) / (den : ℝ) = -((num : ℝ) / (den : ℝ)) := by push_cast; ring
  rw [hneg, Real.exp_neg] at hlb
  have hlb' : (expLB (-num) den k D : ℝ) / (D : ℝ) ≤ (Real.exp ((num : ℝ) / (den : ℝ)))⁻¹ := hlb
  have hmul : (expLB (-num) den k D : ℝ) * Real.exp ((num : ℝ) / (den : ℝ)) ≤ (D : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hlb' (le_of_lt (Real.exp_pos ((num : ℝ) / (den : ℝ))))
    rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _))] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hDR)
    rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hDR), one_mul] at h2
    linarith
  rw [le_div_iff₀ hpR]
  linarith

public theorem log_le_of_expLB {x : ℝ} (hx : 0 < x) (num den : ℤ) (k : ℕ) (D : ℤ)
    (hden : 0 < den) (hD : 0 < D) (h : x * (D : ℝ) ≤ (expLB num den k D : ℝ)) :
    Real.log x ≤ (num : ℝ) / (den : ℝ) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hxexp : x ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
    calc x ≤ (expLB num den k D : ℝ) / (D : ℝ) := (le_div_iff₀ hDR).mpr h
      _ ≤ Real.exp ((num : ℝ) / (den : ℝ)) := expLB_div_le_exp num den k D hden hD
  calc Real.log x ≤ Real.log (Real.exp ((num : ℝ) / (den : ℝ))) := Real.log_le_log hx hxexp
    _ = (num : ℝ) / (den : ℝ) := Real.log_exp _

public theorem le_log_of_expLB {x : ℝ} (_hx : 0 < x) (num den : ℤ) (k : ℕ) (D : ℤ)
    (hden : 0 < den) (hD : 0 < D) (hpos : 0 < expLB (-num) den k D)
    (h : (D : ℝ) ≤ x * (expLB (-num) den k D : ℝ)) :
    (num : ℝ) / (den : ℝ) ≤ Real.log x := by
  have hpR : (0 : ℝ) < (expLB (-num) den k D : ℝ) := by exact_mod_cast hpos
  have hexpx : Real.exp ((num : ℝ) / (den : ℝ)) ≤ x := by
    calc Real.exp ((num : ℝ) / (den : ℝ))
        ≤ (D : ℝ) / (expLB (-num) den k D : ℝ) := exp_le_div_expLB num den k D hden hD hpos
      _ ≤ x := (div_le_iff₀ hpR).mpr (by linarith)
  calc (num : ℝ) / (den : ℝ) = Real.log (Real.exp ((num : ℝ) / (den : ℝ))) := (Real.log_exp _).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hexpx


public noncomputable def divK (p t : ℝ) : ℝ :=
  if p = 1 then 0
  else (p + (1 - p) * t) * Real.log (1 - t + t / p) + (1 - p) * (1 - t) * Real.log (1 - t)

public theorem divK_def (p t : ℝ) :
    divK p t = if p = 1 then 0
      else (p + (1 - p) * t) * Real.log (1 - t + t / p) + (1 - p) * (1 - t) * Real.log (1 - t) := by
  rfl

public theorem divK_zero (p : ℝ) : divK p 0 = 0 := by
  rw [divK_def]; split_ifs <;> simp

public theorem divK_one {p : ℝ} (hp0 : 0 < p) : divK p 1 = -Real.log p := by
  rw [divK_def]
  split_ifs with h
  · subst h; simp
  · simp [Real.log_inv]

private lemma mul_log_ge_sub_one {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hxpos)
    rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hxpos), mul_one] at hmul
    linarith

private lemma mul_log_le_mul_sub_one {x : ℝ} (hx : 0 ≤ x) : x * Real.log x ≤ x * (x - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hxpos) (le_of_lt hxpos)

public theorem divK_nonneg {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht0 : -p ≤ (1 - p) * t) (ht1 : t ≤ 1) : 0 ≤ divK p t := by
  rw [divK_def]
  split_ifs with h
  · exact le_rfl
  · have hp1' : p < 1 := lt_of_le_of_ne hp1 h
    have h1p : 0 < 1 - p := sub_pos.mpr hp1'
    set x1 : ℝ := 1 - t + t / p
    set x2 : ℝ := 1 - t
    have hx1 : 0 ≤ x1 := by
      have : p * x1 = p + (1 - p) * t := by dsimp [x1]; field_simp [ne_of_gt hp0]; ring
      nlinarith
    have hx2 : 0 ≤ x2 := sub_nonneg.mpr ht1
    have h1 := mul_log_ge_sub_one hx1
    have h2 := mul_log_ge_sub_one hx2
    have hcomb : p + (1 - p) * t = p * x1 := by dsimp [x1]; field_simp [ne_of_gt hp0]; ring
    rw [hcomb]
    have hsum : p * (x1 - 1) + (1 - p) * (x2 - 1) = 0 := by
      dsimp [x1, x2]; field_simp [ne_of_gt hp0]; ring
    nlinarith

public theorem divK_le_quad {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht0 : -p ≤ (1 - p) * t) (ht1 : t ≤ 1) :
    divK p t ≤ t ^ 2 * (1 - p) / p := by
  rw [divK_def, ite_eq_right (fun h => absurd h (ne_of_lt hp1))]
  set x1 : ℝ := 1 - t + t / p
  set x2 : ℝ := 1 - t
  have hx1 : 0 ≤ x1 := by
    have : p * x1 = p + (1 - p) * t := by dsimp [x1]; field_simp [ne_of_gt hp0]; ring
    nlinarith
  have hx2 : 0 ≤ x2 := sub_nonneg.mpr ht1
  have h1 := mul_log_le_mul_sub_one hx1
  have h2 := mul_log_le_mul_sub_one hx2
  have hcomb : p + (1 - p) * t = p * x1 := by dsimp [x1]; field_simp [ne_of_gt hp0]; ring
  rw [hcomb]
  have hid : p * (x1 * (x1 - 1)) + (1 - p) * (x2 * (x2 - 1)) = t ^ 2 * (1 - p) / p := by
    dsimp [x1, x2]; field_simp [ne_of_gt hp0]; ring
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  nlinarith

public theorem divK_neg_le_log {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hb0 : 0 ≤ b) (hb1 : b * (1 - p) ≤ p) :
    divK p (-b) ≤ Real.log (1 + b) := by
  rw [divK_def, ite_eq_right (fun h => absurd h (ne_of_lt hp1))]
  set m0 : ℝ := 1 - (-b) + (-b) / p
  set n0 : ℝ := 1 - (-b)
  have hm0 : 0 ≤ m0 := by
    have : p * m0 = p - b * (1 - p) := by dsimp [m0]; field_simp [ne_of_gt hp0]; ring
    nlinarith
  have hm0_le : m0 ≤ n0 := by
    dsimp [m0, n0]; rw [neg_div]; linarith [div_nonneg hb0 (le_of_lt hp0)]
  have hw1 : 0 ≤ p + (1 - p) * (-b) := by nlinarith
  have hw2 : 0 ≤ (1 - p) * (1 - (-b)) := by nlinarith
  have hsum : (p + (1 - p) * (-b)) + (1 - p) * (1 - (-b)) = 1 := by ring
  have hlog1 : (p + (1 - p) * (-b)) * Real.log m0 ≤ (p + (1 - p) * (-b)) * Real.log n0 := by
    rcases eq_or_lt_of_le hm0 with hm00 | hm0p
    · have hw10 : p + (1 - p) * (-b) = 0 := by
        have : p * m0 = p + (1 - p) * (-b) := by dsimp [m0]; field_simp [ne_of_gt hp0]; ring
        rw [← this, ← hm00, mul_zero]
      rw [hw10, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hm0p hm0_le) hw1
  have hn0 : n0 = 1 + b := by dsimp [n0]; ring
  calc (p + (1 - p) * (-b)) * Real.log m0 + (1 - p) * (1 - (-b)) * Real.log n0
      ≤ (p + (1 - p) * (-b)) * Real.log n0 + (1 - p) * (1 - (-b)) * Real.log n0 := by linarith
    _ = ((p + (1 - p) * (-b)) + (1 - p) * (1 - (-b))) * Real.log n0 := by ring
    _ = Real.log (1 + b) := by rw [hsum, one_mul, hn0]

private lemma hasDerivAt_divK_p {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht1 : t < 1) (hq : 0 < p + (1 - p) * t) :
    HasDerivAt (fun x => divK x t)
      ((1 - t) * Real.log (1 + t / (p * (1 - t))) - t / p) p := by
  have hev : (fun x => divK x t) =ᶠ[nhds p]
      (fun x => (x + (1 - x) * t) * Real.log (1 - t + t / x) + (1 - x) * (1 - t) * Real.log (1 - t)) := by
    filter_upwards [eventually_lt_nhds hp1] with x hx
    rw [divK_def, ite_eq_right (fun h => absurd h (ne_of_lt hx))]
  apply HasDerivAt.congr_of_eventuallyEq _ hev
  have harg : 0 < 1 - t + t / p := by
    have : p * (1 - t + t / p) = p + (1 - p) * t := by field_simp [ne_of_gt hp0]; ring
    nlinarith
  have hd_u : HasDerivAt (fun x => x + (1 - x) * t) (1 - t) p := by
    have h := (hasDerivAt_id p).add (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul_const t)
    convert h using 1
    · ext y; simp
    · ring
  have hd_arg : HasDerivAt (fun x => 1 - t + t / x) (-t / p ^ 2) p := by
    have h := (hasDerivAt_const p (1 - t)).add ((hasDerivAt_const p t).div (hasDerivAt_id p) (ne_of_gt hp0))
    convert h using 1
    · ext y; simp [div_eq_mul_inv]
    · simp
  have hd_term1 := hd_u.mul (hd_arg.log (ne_of_gt harg))
  have hd_term2 : HasDerivAt (fun x => (1 - x) * (1 - t) * Real.log (1 - t))
      (-(1 - t) * Real.log (1 - t)) p := by
    have h := (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul_const (1 - t)).mul_const (Real.log (1 - t))
    convert h using 1
    · ext y; simp
    · ring
  have hsum := hd_term1.add hd_term2
  convert hsum using 1
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hrat : 1 + t / (p * (1 - t)) = (1 - t + t / p) / (1 - t) := by
    field_simp [ne_of_gt hp0, ne_of_gt h1t]
  rw [hrat, Real.log_div (ne_of_gt harg) (ne_of_gt h1t)]
  have hcancel : (p + (1 - p) * t) * (-t / p ^ 2 / (1 - t + t / p)) = -t / p := by
    have hparg : p + (1 - p) * t = p * (1 - t + t / p) := by field_simp [ne_of_gt hp0]; ring
    rw [hparg]
    have hmul : p * (1 - t + t / p) * (-t / p ^ 2 / (1 - t + t / p)) = p * (-t / p ^ 2) := by
      rw [mul_div_assoc', mul_comm (p * (1 - t + t / p)), mul_div_assoc, mul_div_cancel_right₀ _ (ne_of_gt harg)]
      ring
    rw [hmul]; field_simp [ne_of_gt hp0]
  rw [hcancel]; ring

public theorem divK_antitone_p {p m t : ℝ} (hp0 : 0 < p) (hpm : p ≤ m) (hm1 : m ≤ 1)
    (ht0 : -p ≤ (1 - p) * t) (ht1 : t ≤ 1) :
    divK m t ≤ divK p t := by
  rcases eq_or_lt_of_le hm1 with rfl | hm1'
  · rw [divK_def]; simp only [↓reduceIte]
    exact divK_nonneg hp0 (hpm.trans le_rfl) ht0 ht1
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · rw [divK_one hp0, divK_one (lt_of_lt_of_le hp0 hpm)]
      linarith [Real.log_le_log hp0 hpm]
    · have h1t : 0 < 1 - t := sub_pos.mpr ht1'
      have hcont : ContinuousOn (fun x => divK x t) (Set.Icc p m) := by
        intro x hx
        have hx0 : 0 < x := lt_of_lt_of_le hp0 hx.1
        have hx1 : x < 1 := lt_of_le_of_lt hx.2 hm1'
        have hq : 0 ≤ x + (1 - x) * t := by
          have : (x - p) * (1 - t) ≥ 0 := mul_nonneg (sub_nonneg.mpr hx.1) (le_of_lt h1t)
          linarith
        have hev : (fun y => divK y t) =ᶠ[nhds x]
            (fun y => (y + (1 - y) * t) * Real.log (1 - t + t / y) + (1 - y) * (1 - t) * Real.log (1 - t)) := by
          filter_upwards [eventually_lt_nhds hx1] with y hy
          rw [divK_def, ite_eq_right (fun h => absurd h (ne_of_lt hy))]
        refine ContinuousAt.continuousWithinAt ?_
        rw [continuousAt_congr hev]
        rcases eq_or_lt_of_le hq with hq0 | hqp
        ·
          have hc1 : ContinuousAt (fun y => y * (1 - t + t / y) * Real.log (1 - t + t / y)) x := by
            have hmul : ContinuousAt (fun y : ℝ => y) x := continuousAt_id
            have harg : ContinuousAt (fun y : ℝ => 1 - t + t / y) x :=
              continuousAt_const.add (continuousAt_const.div continuousAt_id (ne_of_gt hx0))
            have hml : ContinuousAt (fun z : ℝ => z * Real.log z) (1 - t + t / x) :=
              Real.continuous_mul_log.continuousAt
            have := hmul.mul (hml.comp (f := fun y => 1 - t + t / y) harg)
            convert this using 1
            ext y; simp [mul_assoc]
          have hrew : (fun y => (y + (1 - y) * t) * Real.log (1 - t + t / y)) =ᶠ[nhds x]
              (fun y => y * (1 - t + t / y) * Real.log (1 - t + t / y)) := by
            filter_upwards [eventually_gt_nhds hx0] with y hy
            have : y + (1 - y) * t = y * (1 - t + t / y) := by field_simp [ne_of_gt hy]; ring
            rw [this]
          have hc2 : ContinuousAt (fun y => (1 - y) * (1 - t) * Real.log (1 - t)) x := by fun_prop
          exact (hc1.congr hrew.symm).add hc2
        · have hargp : 0 < 1 - t + t / x := by
            have : x * (1 - t + t / x) = x + (1 - x) * t := by field_simp [ne_of_gt hx0]; ring
            nlinarith
          have hc1 : ContinuousAt (fun y => (y + (1 - y) * t) * Real.log (1 - t + t / y)) x :=
            (continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)).mul
              ((continuousAt_const.add (continuousAt_const.div continuousAt_id (ne_of_gt hx0))).log (ne_of_gt hargp))
          have hc2 : ContinuousAt (fun y => (1 - y) * (1 - t) * Real.log (1 - t)) x := by fun_prop
          exact hc1.add hc2
      have hderiv_int : ∀ x ∈ interior (Set.Icc p m),
          HasDerivAt (fun y => divK y t) ((1 - t) * Real.log (1 + t / (x * (1 - t))) - t / x) x := by
        intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans hp0 hx.1
        have hx1 : x < 1 := lt_trans hx.2 hm1'
        have hq : 0 < x + (1 - x) * t := by
          have : 0 < (x - p) * (1 - t) := mul_pos (sub_pos.mpr hx.1) h1t
          linarith
        exact hasDerivAt_divK_p hx0 hx1 ht1' hq
      have hanti : AntitoneOn (fun x => divK x t) (Set.Icc p m) :=
        antitoneOn_of_deriv_nonpos (convex_Icc p m) hcont
          (fun x hx => (hderiv_int x hx).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hderiv_int x hx).deriv]
            rw [interior_Icc] at hx
            have hx0 : 0 < x := lt_trans hp0 hx.1
            have hq : 0 < x + (1 - x) * t := by
              have : 0 < (x - p) * (1 - t) := mul_pos (sub_pos.mpr hx.1) h1t
              linarith
            have hpos_arg : 0 < 1 + t / (x * (1 - t)) := by
              have : x * (1 - t) * (1 + t / (x * (1 - t))) = x + (1 - x) * t := by
                field_simp [ne_of_gt hx0, ne_of_gt h1t]; ring
              have hden : 0 < x * (1 - t) := mul_pos hx0 h1t
              nlinarith
            have hlog := Real.log_le_sub_one_of_pos hpos_arg
            have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt h1t)
            have hsimp : (1 - t) * (1 + t / (x * (1 - t)) - 1) = t / x := by
              field_simp [ne_of_gt hx0, ne_of_gt h1t]; ring
            linarith)
      exact hanti (Set.left_mem_Icc.mpr hpm) (Set.right_mem_Icc.mpr hpm) hpm

public theorem divK_convexOn_p {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ConvexOn ℝ (Set.Ioo 0 1) (fun p => divK p t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hd1 : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => divK x t) ((1 - t) * Real.log (1 + t / (p * (1 - t))) - t / p) p := by
    intro p hp
    have hq : 0 < p + (1 - p) * t := by nlinarith [hp.1, hp.2]
    exact hasDerivAt_divK_p hp.1 hp.2 ht1 hq
  have hd1_eq : Set.EqOn (deriv (fun x => divK x t))
      (fun p => (1 - t) * Real.log (1 + t / (p * (1 - t))) - t / p) (Set.Ioo 0 1) :=
    fun p hp => (hd1 p hp).deriv
  have hd2 : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => (1 - t) * Real.log (1 + t / (x * (1 - t))) - t / x)
        (t ^ 2 / (p ^ 2 * (p + (1 - p) * t))) p := by
    intro p hp
    have hp0 : 0 < p := hp.1
    have hq : 0 < p + (1 - p) * t := by nlinarith [hp.1, hp.2]
    have hpos : 0 < 1 + t / (p * (1 - t)) := by
      have : p * (1 - t) * (1 + t / (p * (1 - t))) = p + (1 - p) * t := by
        field_simp [ne_of_gt hp0, ne_of_gt h1t]; ring
      nlinarith [mul_pos hp0 h1t]
    have hden_d : HasDerivAt (fun x => x * (1 - t)) (1 - t) p := by
      simpa using (hasDerivAt_id p).mul_const (1 - t)
    have hfrac_d : HasDerivAt (fun x => t / (x * (1 - t))) (-t / (p ^ 2 * (1 - t))) p := by
      have h := (hasDerivAt_const p t).div hden_d (ne_of_gt (mul_pos hp0 h1t))
      convert h using 1; field_simp [ne_of_gt hp0, ne_of_gt h1t]; ring
    have hlog_d := ((hasDerivAt_const p (1 : ℝ)).add hfrac_d).log (ne_of_gt hpos)
    have ht1_d := hlog_d.const_mul (1 - t)
    have ht2_d : HasDerivAt (fun x => t / x) (-t / p ^ 2) p := by
      have h := (hasDerivAt_const p t).div (hasDerivAt_id p) (ne_of_gt hp0)
      convert h using 1
      · ext x; simp [div_eq_mul_inv]
      · simp
    have hsub := ht1_d.sub ht2_d
    convert hsub using 1
    dsimp only [Pi.add_apply]
    have hpos_eq : 1 + t / (p * (1 - t)) = (p + (1 - p) * t) / (p * (1 - t)) := by
      field_simp [ne_of_gt hp0, ne_of_gt h1t]; ring
    rw [hpos_eq]
    have h1 : (1 - t) * ((0 + -t / (p ^ 2 * (1 - t))) / ((p + (1 - p) * t) / (p * (1 - t)))) =
        -t * (1 - t) / (p * (p + (1 - p) * t)) := by
      rw [zero_add]
      field_simp [ne_of_gt hp0, ne_of_gt h1t, ne_of_gt hq]
    rw [h1]
    have hfin : -t * (1 - t) / (p * (p + (1 - p) * t)) - -t / p ^ 2 = t ^ 2 / (p ^ 2 * (p + (1 - p) * t)) := by
      have hp2ne : p ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hp0)
      have hden1 : p * (p + (1 - p) * t) ≠ 0 := ne_of_gt (mul_pos hp0 hq)
      have hden2 : p ^ 2 * (p + (1 - p) * t) ≠ 0 := ne_of_gt (mul_pos (sq_pos_of_pos hp0) hq)
      rw [div_sub_div _ _ hden1 hp2ne, div_eq_div_iff (mul_ne_zero hden1 hp2ne) hden2]
      ring
    exact hfin.symm
  refine convexOn_of_deriv2_nonneg' (convex_Ioo 0 1)
    (fun p hp => (hd1 p hp).differentiableAt.differentiableWithinAt) ?_ ?_
  · intro p hp
    have h := (hd2 p hp).differentiableAt.differentiableWithinAt (s := Set.Ioo 0 1)
    exact h.congr hd1_eq (hd1_eq hp)
  · intro p hp
    have hderiv_eq : deriv (deriv (fun x => divK x t)) p =
        deriv (fun x => (1 - t) * Real.log (1 + t / (x * (1 - t))) - t / x) p := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hp] with x hx
      exact hd1_eq hx
    change 0 ≤ deriv (deriv (fun x => divK x t)) p
    rw [hderiv_eq, (hd2 p hp).deriv]
    have hq : 0 < p + (1 - p) * t := by nlinarith [hp.1, hp.2]
    positivity


@[expose] public def Avoids {α : Type*} (c : α → α → Fin 3) (W : Finset α) (k : Fin 3 → ℕ) : Prop :=
  ∀ col : Fin 3, ∀ S : Finset α, S ⊆ W → S.card = k col →
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ c u v ≠ col

@[expose] public def colorNbhd {α : Type*} [DecidableEq α]
    (c : α → α → Fin 3) (W : Finset α) (col : Fin 3) (v : α) : Finset α :=
  W.filter fun w => w ≠ v ∧ c v w = col

public theorem avoids_ge_two {α : Type*} {c : α → α → Fin 3} {W : Finset α} {k : Fin 3 → ℕ}
    (hA : Avoids c W k) (hW : W.Nonempty) (col : Fin 3) : 2 ≤ k col := by
  by_contra hlt
  push Not at hlt
  match hk : k col with
  | 0 =>
    obtain ⟨u, hu, _⟩ := hA col ∅ (Finset.empty_subset W) (by simp [hk])
    exact absurd hu (Finset.notMem_empty u)
  | 1 =>
    obtain ⟨v, hv⟩ := hW
    obtain ⟨u, hu, w, hw, hne, _⟩ := hA col {v} (Finset.singleton_subset_iff.mpr hv) (by simp [hk])
    simp only [Finset.mem_singleton] at hu hw
    exact hne (hu.trans hw.symm)
  | _ + 2 => omega

public theorem avoids_colorNbhd {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} (hsym : ∀ u v, c u v = c v u)
    {W : Finset α} {k : Fin 3 → ℕ} (hA : Avoids c W k)
    {v : α} (hv : v ∈ W) (col : Fin 3) :
    Avoids c (colorNbhd c W col v) (Function.update k col (k col - 1)) := by
  intro j S hS hcard
  by_cases hj : j = col
  · subst hj
    simp only [Function.update_self] at hcard
    have hvnot : v ∉ S := fun h => by
      have hmem := hS h
      simp only [colorNbhd, Finset.mem_filter] at hmem
      exact hmem.2.1 rfl
    have hk2 : 2 ≤ k j := avoids_ge_two hA ⟨v, hv⟩ j
    have hsub : insert v S ⊆ W := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hv
      · exact (Finset.mem_filter.mp (hS hxS)).1
    have hcard' : (insert v S).card = k j := by
      rw [Finset.card_insert_of_notMem hvnot, hcard]; omega
    obtain ⟨u, hu, w, hw, hne, hcol⟩ := hA j (insert v S) hsub hcard'
    rcases Finset.mem_insert.mp hu with rfl | huS <;>
    rcases Finset.mem_insert.mp hw with rfl | hwS
    · exact absurd rfl hne
    · exact absurd (Finset.mem_filter.mp (hS hwS)).2.2 hcol
    · exact absurd (by rw [hsym]; exact (Finset.mem_filter.mp (hS huS)).2.2) hcol
    · exact ⟨u, huS, w, hwS, hne, hcol⟩
  · simp only [Function.update_of_ne hj] at hcard
    exact hA j S (hS.trans (Finset.filter_subset _ _)) hcard

public theorem sum_card_colorNbhd {α : Type*} [DecidableEq α]
    (c : α → α → Fin 3) (W : Finset α) {v : α} (hv : v ∈ W) :
    ∑ col : Fin 3, (colorNbhd c W col v).card = W.card - 1 := by
  have hpart : (W.erase v) = Finset.univ.biUnion (fun col : Fin 3 => colorNbhd c W col v) := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and, colorNbhd,
      Finset.mem_filter]
    constructor
    · rintro ⟨hne, hw⟩; exact ⟨c v w, hw, hne, rfl⟩
    · rintro ⟨col, hw, hne, _⟩; exact ⟨hne, hw⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)))
      (fun col : Fin 3 => colorNbhd c W col v) := by
    intro c1 _ c2 _ hne
    change Disjoint (colorNbhd c W c1 v) (colorNbhd c W c2 v)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [colorNbhd, Finset.mem_filter] at hw1 hw2
    exact hne (hw1.2.2.symm.trans hw2.2.2)
  have hcard := Finset.card_biUnion hdisj
  rw [← hpart, Finset.card_erase_of_mem hv] at hcard
  exact hcard.symm

public theorem elem_entropy_prod {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} (hsym : ∀ u v, c u v = c v u)
    {β : Fin 3 → ℝ} (hβpos : ∀ i, 0 < β i) (hβsum : ∑ i : Fin 3, β i ≤ 1) :
    ∀ (s : ℕ) (W : Finset α) (k : Fin 3 → ℕ),
      (∑ i : Fin 3, k i) = s → Avoids c W k →
      (W.card : ℝ) + 1 ≤ ∏ i : Fin 3, (β i)⁻¹ ^ (k i) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro W k hsum hA
    have hβlt1 : ∀ i, β i < 1 := fun i => by
      have h0 : 0 < β 0 := hβpos 0
      have h1 : 0 < β 1 := hβpos 1
      have h2 : 0 < β 2 := hβpos 2
      rw [Fin.sum_univ_three] at hβsum
      fin_cases i <;> dsimp <;> linarith
    have hinv1 : ∀ i, 1 ≤ (β i)⁻¹ := fun i =>
      (one_le_inv₀ (hβpos i)).mpr (le_of_lt (hβlt1 i))
    by_cases hW : W.Nonempty
    · obtain ⟨v, hv⟩ := hW
      have hk2 : ∀ i, 2 ≤ k i := avoids_ge_two hA ⟨v, hv⟩
      have hnb : ∀ col : Fin 3, ((colorNbhd c W col v).card : ℝ) + 1 ≤
          β col * ∏ i : Fin 3, (β i)⁻¹ ^ (k i) := by
        intro col
        have hlt_sum : ∑ i : Fin 3, Function.update k col (k col - 1) i < s := by
          rw [← hsum]
          have : ∑ i : Fin 3, Function.update k col (k col - 1) i + 1 = ∑ i : Fin 3, k i := by
            rw [Fin.sum_univ_three, Fin.sum_univ_three]
            have h0 := hk2 0; have h1 := hk2 1; have h2 := hk2 2
            fin_cases col <;> dsimp [Function.update] <;> omega
          omega
        have hrec := ih _ hlt_sum (colorNbhd c W col v) (Function.update k col (k col - 1)) rfl
          (avoids_colorNbhd hsym hA hv col)
        have hprod : ∏ i : Fin 3, (β i)⁻¹ ^ (Function.update k col (k col - 1) i) =
            β col * ∏ i : Fin 3, (β i)⁻¹ ^ (k i) := by
          rw [Fin.prod_univ_three, Fin.prod_univ_three]
          have hne0 := ne_of_gt (hβpos 0)
          have hne1 := ne_of_gt (hβpos 1)
          have hne2 := ne_of_gt (hβpos 2)
          have hpow_pred : ∀ (b : ℝ) (n : ℕ), b ≠ 0 → 1 ≤ n → b⁻¹ ^ (n - 1) = b * b⁻¹ ^ n := fun b n hb hn => by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            simp [pow_succ]; field_simp [hb]
          have hp0 := hpow_pred (β 0) (k 0) hne0 (by have := hk2 0; omega)
          have hp1 := hpow_pred (β 1) (k 1) hne1 (by have := hk2 1; omega)
          have hp2 := hpow_pred (β 2) (k 2) hne2 (by have := hk2 2; omega)
          fin_cases col <;> dsimp [Function.update]
          · rw [hp0]; ring
          · rw [hp1]; ring
          · rw [hp2]; ring
        linarith
      have hcard_sum : (W.card : ℝ) + 1 ≤ ∑ col : Fin 3, (((colorNbhd c W col v).card : ℝ) + 1) := by
        have hs := sum_card_colorNbhd c W hv
        have hWpos : 1 ≤ W.card := Finset.Nonempty.card_pos ⟨v, hv⟩
        have hsR : ∑ col : Fin 3, ((colorNbhd c W col v).card : ℝ) = (W.card : ℝ) - 1 := by
          have : (∑ col : Fin 3, (colorNbhd c W col v).card : ℕ) + 1 = W.card := by omega
          exact_mod_cast (by
            have h1 : ((∑ col : Fin 3, (colorNbhd c W col v).card : ℕ) : ℝ) + 1 = (W.card : ℝ) := by
              exact_mod_cast this
            rw [Nat.cast_sum] at h1
            linarith : ∑ col : Fin 3, ((colorNbhd c W col v).card : ℝ) = (W.card : ℝ) - 1)
        rw [Finset.sum_add_distrib, hsR]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        norm_num; linarith
      have hsum_ub : ∑ col : Fin 3, (((colorNbhd c W col v).card : ℝ) + 1) ≤
          (∑ col : Fin 3, β col) * ∏ i : Fin 3, (β i)⁻¹ ^ (k i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun col _ => hnb col
      have hprod_pos : 0 ≤ ∏ i : Fin 3, (β i)⁻¹ ^ (k i) :=
        Finset.prod_nonneg fun i _ => pow_nonneg (inv_nonneg.mpr (le_of_lt (hβpos i))) _
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hW]
      simp only [Finset.card_empty, Nat.cast_zero, zero_add]
      rw [Fin.prod_univ_three]
      have h0 : 1 ≤ (β 0)⁻¹ ^ k 0 := one_le_pow₀ (hinv1 0)
      have h1 : 1 ≤ (β 1)⁻¹ ^ k 1 := one_le_pow₀ (hinv1 1)
      have h2 : 1 ≤ (β 2)⁻¹ ^ k 2 := one_le_pow₀ (hinv1 2)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h0 h1) h2

public theorem elem_entropy_log {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} (hsym : ∀ u v, c u v = c v u)
    {W : Finset α} {k : Fin 3 → ℕ} (hW : W.Nonempty) (hA : Avoids c W k)
    {β : Fin 3 → ℝ} (hβpos : ∀ i, 0 < β i) (hβsum : ∑ i : Fin 3, β i ≤ 1) :
    Real.log W.card < ∑ i : Fin 3, (k i : ℝ) * Real.log (1 / β i) := by
  have hprod := elem_entropy_prod hsym hβpos hβsum _ W k rfl hA
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hlt : (W.card : ℝ) < ∏ i : Fin 3, (β i)⁻¹ ^ (k i) := by linarith
  have hlog := Real.log_lt_log hWpos hlt
  have hlog_prod : Real.log (∏ i : Fin 3, (β i)⁻¹ ^ (k i)) =
      ∑ i : Fin 3, (k i : ℝ) * Real.log (1 / β i) := by
    rw [Real.log_prod fun i _ => ne_of_gt (pow_pos (inv_pos.mpr (hβpos i)) _)]
    congr 1; ext i
    rw [Real.log_pow, one_div]
  linarith

public theorem elem_entropy_h1 {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} (hsym : ∀ u v, c u v = c v u)
    {W : Finset α} {k : Fin 3 → ℕ} (hW : W.Nonempty) (hA : Avoids c W k)
    {P K l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hlsum : l1 + l2 ≤ 1)
    (hPK : Real.exp (-P) + Real.exp (-K) ≤ 1) :
    Real.log W.card < P * (k 0 : ℝ) + K * ((k 1 : ℝ) + (k 2 : ℝ)) +
      (k 1 : ℝ) * Real.log (1 / l1) + (k 2 : ℝ) * Real.log (1 / l2) := by
  let β : Fin 3 → ℝ := ![Real.exp (-P), l1 * Real.exp (-K), l2 * Real.exp (-K)]
  have hβpos : ∀ i, 0 < β i := fun i => by fin_cases i <;> simp [β] <;> positivity
  have hβsum : ∑ i : Fin 3, β i ≤ 1 := by
    rw [Fin.sum_univ_three]; dsimp [β]
    have hexp : 0 < Real.exp (-K) := Real.exp_pos _
    nlinarith
  have hlog := elem_entropy_log hsym hW hA hβpos hβsum
  rw [Fin.sum_univ_three] at hlog
  dsimp [β] at hlog
  have h0 : Real.log (1 / Real.exp (-P)) = P := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have h1 : Real.log (1 / (l1 * Real.exp (-K))) = K + Real.log (1 / l1) := by
    rw [one_div, mul_inv, Real.log_mul (ne_of_gt (inv_pos.mpr hl1)) (ne_of_gt (inv_pos.mpr (Real.exp_pos _))),
      ← Real.exp_neg, neg_neg, Real.log_exp, ← one_div]; ring
  have h2 : Real.log (1 / (l2 * Real.exp (-K))) = K + Real.log (1 / l2) := by
    rw [one_div, mul_inv, Real.log_mul (ne_of_gt (inv_pos.mpr hl2)) (ne_of_gt (inv_pos.mpr (Real.exp_pos _))),
      ← Real.exp_neg, neg_neg, Real.log_exp, ← one_div]; ring
  rw [h0, h1, h2] at hlog
  linarith

public theorem elem_entropy_tail10 {α : Type*} [DecidableEq α]
    {c : α → α → Fin 3} (hsym : ∀ u v, c u v = c v u)
    {W : Finset α} {k : Fin 3 → ℕ} (hW : W.Nonempty) (hA : Avoids c W k)
    {P K l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hlsum : l1 + l2 ≤ 1)
    (ht10 : 10 * (k 0 : ℝ) ≤ (k 1 : ℝ) + (k 2 : ℝ))
    (hK : Real.log (11 / 10 : ℝ) < K)
    (hPK : Real.log (11 : ℝ) + 10 * Real.log (11 / 10 : ℝ) < P + 10 * K) :
    Real.log W.card < P * (k 0 : ℝ) + K * ((k 1 : ℝ) + (k 2 : ℝ)) +
      (k 1 : ℝ) * Real.log (1 / l1) + (k 2 : ℝ) * Real.log (1 / l2) := by
  let β : Fin 3 → ℝ := ![1 / 11, (10 / 11) * l1, (10 / 11) * l2]
  have hβpos : ∀ i, 0 < β i := fun i => by fin_cases i <;> simp [β] <;> positivity
  have hβsum : ∑ i : Fin 3, β i ≤ 1 := by
    rw [Fin.sum_univ_three]; dsimp [β]; linarith
  have hlog := elem_entropy_log hsym hW hA hβpos hβsum
  rw [Fin.sum_univ_three] at hlog
  dsimp [β] at hlog
  have h0 : Real.log (1 / (1 / 11 : ℝ)) = Real.log 11 := by norm_num
  have h1 : Real.log (1 / ((10 / 11 : ℝ) * l1)) = Real.log (11 / 10 : ℝ) + Real.log (1 / l1) := by
    have : (1 : ℝ) / ((10 / 11 : ℝ) * l1) = (11 / 10 : ℝ) * (1 / l1) := by
      field_simp [ne_of_gt hl1]
    rw [this, Real.log_mul (by norm_num) (ne_of_gt (div_pos one_pos hl1))]
  have h2 : Real.log (1 / ((10 / 11 : ℝ) * l2)) = Real.log (11 / 10 : ℝ) + Real.log (1 / l2) := by
    have : (1 : ℝ) / ((10 / 11 : ℝ) * l2) = (11 / 10 : ℝ) * (1 / l2) := by
      field_simp [ne_of_gt hl2]
    rw [this, Real.log_mul (by norm_num) (ne_of_gt (div_pos one_pos hl2))]
  rw [h0, h1, h2] at hlog
  have hk0 : (1 : ℝ) ≤ (k 0 : ℝ) := by
    have := avoids_ge_two hA hW 0
    exact_mod_cast (by omega : 1 ≤ k 0)
  have hdiff : (P * (k 0 : ℝ) + K * ((k 1 : ℝ) + (k 2 : ℝ))) -
      ((k 0 : ℝ) * Real.log 11 + ((k 1 : ℝ) + (k 2 : ℝ)) * Real.log (11 / 10 : ℝ)) =
      (k 0 : ℝ) * (P + 10 * K - Real.log 11 - 10 * Real.log (11 / 10 : ℝ)) +
      ((k 1 : ℝ) + (k 2 : ℝ) - 10 * (k 0 : ℝ)) * (K - Real.log (11 / 10 : ℝ)) := by ring
  have hdiff_pos : 0 < (k 0 : ℝ) * (P + 10 * K - Real.log 11 - 10 * Real.log (11 / 10 : ℝ)) +
      ((k 1 : ℝ) + (k 2 : ℝ) - 10 * (k 0 : ℝ)) * (K - Real.log (11 / 10 : ℝ)) := by
    nlinarith
  linarith

end ThreeColorDiagonalRamseyImpl
