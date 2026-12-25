module

public import GranvilleLumley.RoughAsymp
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

open Finset Filter Real Topology

namespace GranvilleLumley

lemma shiftedPosCount_le_int_window (N X L : ℕ) :
    shiftedPosCount N X L ≤
      ((Finset.Icc (X : ℤ) ((X : ℤ) + (L : ℕ))).filter
        (fun n : ℤ => Nat.Coprime n.natAbs N)).card := by
  unfold shiftedPosCount
  refine Finset.card_le_card_of_injOn (fun t : ℕ => ((X + t : ℕ) : ℤ)) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.natAbs_natCast]
    exact ht.2
  · intro t₁ _ t₂ _ heq
    dsimp only at heq
    omega

private lemma twoShift_algebra_core
    {θ₁ θ₂ G₁ G₂ c δ M_G Lr L1r M1r M2r : ℝ}
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hG₁_pos : 0 < G₁)
    (hc0 : 0 ≤ c) (hδ_pos : 0 < δ) (hδ16 : δ ≤ 1 / 16) (hδ_G1 : δ < G₁) (hδ_G2 : δ < G₂)
    (hMG_eq : M_G = max (max G₁ G₂) 1 + 1 / θ₁ + 1)
    (hδ_gap : δ * (32 * M_G ^ 2) ≤ G₁ * G₂ - c)
    (hL_pos : 0 < Lr) (hL1_pos : 0 < L1r)
    (hL_ratio : (1 - δ) * L1r ≤ Lr) (h1_le_δL : 1 ≤ δ * Lr)
    (hM2_nn : 0 ≤ M2r)
    (hM1 : M1r ≤ θ₁ * (1 + δ)) (hM2 : M2r ≤ (θ₂ / θ₁) * (1 + δ)) :
    c * (L1r * (M1r * M2r)) ≤
      ((((1 - δ) * Lr - 1) * (θ₁ * (G₁ - δ)) - δ * Lr) *
        (Lr * ((θ₂ / θ₁) * (G₂ - δ)))) / L1r := by
  have h1θ_nn : 0 ≤ 1 / θ₁ := by positivity
  have hG1_le : G₁ ≤ M_G := by
    have h1 : G₁ ≤ max (max G₁ G₂) 1 := (le_max_left G₁ G₂).trans (le_max_left _ _)
    linarith only [h1, h1θ_nn, hMG_eq]
  have hG2_le : G₂ ≤ M_G := by
    have h1 : G₂ ≤ max (max G₁ G₂) 1 := (le_max_right G₁ G₂).trans (le_max_left _ _)
    linarith only [h1, h1θ_nn, hMG_eq]
  have h1θ_le : 1 / θ₁ ≤ M_G := by
    have h1 : 0 ≤ max (max G₁ G₂) 1 := le_trans (by norm_num) (le_max_right (max G₁ G₂) 1)
    linarith only [h1, hMG_eq]
  have h1_le : 1 ≤ M_G := by
    have h1 : 1 ≤ max (max G₁ G₂) 1 := le_max_right _ _
    linarith only [h1, h1θ_nn, hMG_eq]
  have hG12_le : G₁ * G₂ ≤ M_G ^ 2 := by nlinarith only [hG₁_pos, hδ_pos, hδ_G2, hG1_le, hG2_le]
  have hA : G₁ - 4 * M_G * δ ≤ (1 - 2 * δ) * (G₁ - δ) - δ / θ₁ := by
    have hEq : δ / θ₁ = δ * (1 / θ₁) := div_eq_mul_one_div δ θ₁
    nlinarith only [hEq, hδ_pos, hG1_le, h1θ_le, h1_le]
  have hG2_nn : 0 ≤ G₂ - δ := by linarith only [hδ_G2]
  have hB : G₁ * G₂ - 6 * M_G ^ 2 * δ ≤ ((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * (G₂ - δ) := by
    have h1 := mul_le_mul_of_nonneg_right hA hG2_nn
    have hG1_M2 : G₁ ≤ M_G ^ 2 := by nlinarith only [hG1_le, h1_le]
    have hMG2 : M_G * G₂ ≤ M_G ^ 2 := by nlinarith only [hG2_le, h1_le]
    have h4d2 : 0 ≤ 4 * M_G * δ ^ 2 := by positivity
    nlinarith only [h1, hG1_M2, hMG2, h4d2, hδ_pos]
  have hM_sq_nn : 0 ≤ M_G ^ 2 := sq_nonneg M_G
  have hB_nn : 0 ≤ G₁ * G₂ - 6 * M_G ^ 2 * δ := by
    nlinarith only [hδ_gap, hc0, hδ_pos, hM_sq_nn]
  have hmid_nn : 0 ≤ ((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * (G₂ - δ) := hB_nn.trans hB
  have hC : G₁ * G₂ - 10 * M_G ^ 2 * δ ≤
      ((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * (G₂ - δ) * (1 - δ) ^ 2 := by
    have h1d2 : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith only [sq_nonneg δ]
    have h2 : (G₁ * G₂ - 6 * M_G ^ 2 * δ) * (1 - 2 * δ) ≤
        ((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * (G₂ - δ) * (1 - δ) ^ 2 :=
      (mul_le_mul_of_nonneg_left h1d2 hB_nn).trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
    have h12d2 : 0 ≤ 12 * M_G ^ 2 * δ ^ 2 := by positivity
    nlinarith only [h2, hG12_le, hδ_pos, h12d2]
  have hLHS : c * (1 + δ) ^ 2 ≤ c + 4 * M_G ^ 2 * δ := by
    have hc_le : c ≤ M_G ^ 2 := by nlinarith only [hδ_gap, hG12_le, hδ_pos, hM_sq_nn]
    have h1 : (1 + δ) ^ 2 ≤ 1 + 4 * δ := by nlinarith only [hδ_pos, hδ16]
    nlinarith only [h1, hc0, hc_le, hδ_pos]
  have hnum_core : c * (1 + δ) ^ 2 ≤
      ((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * (G₂ - δ) * (1 - δ) ^ 2 := by
    nlinarith only [hLHS, hC, hδ_gap, hδ_pos, hM_sq_nn]
  rw [le_div_iff₀ hL1_pos]
  have hprod_M : M1r * M2r ≤ θ₁ * (θ₂ / θ₁) * (1 + δ) ^ 2 := by
    have h3 := mul_le_mul hM1 hM2 hM2_nn (by positivity)
    have hEq : (θ₁ * (1 + δ)) * ((θ₂ / θ₁) * (1 + δ)) = θ₁ * (θ₂ / θ₁) * (1 + δ) ^ 2 := by ring
    linarith only [h3, hEq]
  have hleft_factor :
      θ₁ * (((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * Lr) ≤
        ((1 - δ) * Lr - 1) * (θ₁ * (G₁ - δ)) - δ * Lr := by
    have hEq : θ₁ * (((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * Lr) =
        ((1 - 2 * δ) * Lr) * (θ₁ * (G₁ - δ)) - δ * Lr := by field_simp [hθ₁_pos.ne']
    rw [hEq]
    have hG1_nn : 0 ≤ θ₁ * (G₁ - δ) := mul_nonneg hθ₁_pos.le (by linarith only [hδ_G1])
    nlinarith only [h1_le_δL, hG1_nn]
  have hL2_ge : (1 - δ) ^ 2 * L1r ^ 2 ≤ Lr ^ 2 := by
    have h1δ_nn : 0 ≤ 1 - δ := by linarith only [hδ16]
    have h1 := mul_le_mul hL_ratio hL_ratio (mul_nonneg h1δ_nn hL1_pos.le) hL_pos.le
    have hEq : ((1 - δ) * L1r) * ((1 - δ) * L1r) = (1 - δ) ^ 2 * L1r ^ 2 := by ring
    nlinarith only [h1, hEq]
  have hθ_nn : 0 ≤ θ₁ * (θ₂ / θ₁) := by positivity
  have hRHS_ge :
      θ₁ * (θ₂ / θ₁) * (((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * (G₂ - δ) * (1 - δ) ^ 2) * L1r ^ 2 ≤
      (((1 - δ) * Lr - 1) * (θ₁ * (G₁ - δ)) - δ * Lr) * (Lr * ((θ₂ / θ₁) * (G₂ - δ))) := by
    have hfac2_nn : 0 ≤ Lr * ((θ₂ / θ₁) * (G₂ - δ)) := mul_nonneg hL_pos.le (mul_nonneg (div_nonneg hθ₂_pos.le hθ₁_pos.le) hG2_nn)
    have h1 := mul_le_mul_of_nonneg_right hleft_factor hfac2_nn
    have hEq1 : θ₁ * (((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * Lr) * (Lr * ((θ₂ / θ₁) * (G₂ - δ))) =
        θ₁ * (θ₂ / θ₁) * (((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * (G₂ - δ)) * Lr ^ 2 := by ring
    have hEq2 : θ₁ * (θ₂ / θ₁) * (((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * (G₂ - δ) * (1 - δ) ^ 2) * L1r ^ 2 =
        θ₁ * (θ₂ / θ₁) * (((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * (G₂ - δ)) * ((1 - δ) ^ 2 * L1r ^ 2) := by ring
    have h2 := mul_le_mul_of_nonneg_left hL2_ge (mul_nonneg hθ_nn hmid_nn)
    rw [← hEq2, ← hEq1] at h2
    exact h2.trans h1
  have hLHS_le : c * (L1r * (M1r * M2r)) * L1r ≤ θ₁ * (θ₂ / θ₁) * (c * (1 + δ) ^ 2) * L1r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_M hc0) (sq_nonneg L1r)
    have hEqL : c * (L1r * (M1r * M2r)) * L1r = c * (M1r * M2r) * L1r ^ 2 := by ring
    have hEqR : c * (θ₁ * (θ₂ / θ₁) * (1 + δ) ^ 2) * L1r ^ 2 = θ₁ * (θ₂ / θ₁) * (c * (1 + δ) ^ 2) * L1r ^ 2 := by ring
    linarith only [h1, hEqL, hEqR]
  have hmid_ineq :
      θ₁ * (θ₂ / θ₁) * (c * (1 + δ) ^ 2) * L1r ^ 2 ≤
      θ₁ * (θ₂ / θ₁) * (((1 - 2 * δ) * (G₁ - δ) - δ / θ₁) * (G₂ - δ) * (1 - δ) ^ 2) * L1r ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_core hθ_nn) (sq_nonneg L1r)
  exact hLHS_le.trans (hmid_ineq.trans hRHS_ge)

theorem twoShift_eventually_ge (cR : SmoothCert) (cW : RoughCert)
    {θ₁ θ₂ c : ℝ} (hθ₂ : 0 < θ₂) (hθ₁₂ : θ₂ < θ₁) (hθ₁ : θ₁ < 1) (hu2 : 2 / θ₁ ≤ 5)
    (hG₁_pos : 0 < certBandG cR cW 2 θ₁)
    (hG₂_pos : 0 < certBandG cR cW (2 / θ₁) (θ₂ / θ₁))
    (hc : c < certBandG cR cW 2 θ₁ * certBandG cR cW (2 / θ₁) (θ₂ / θ₁)) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p.Prime →
      ∃ x : ℤ,
        c * (((p ^ 2 + 1 : ℕ) : ℝ) * ((Nat.totient (primorial p) : ℝ) / (primorial p : ℝ))) ≤
          (((Finset.Icc x (x + (p ^ 2 : ℕ))).filter
            (fun n : ℤ => Nat.Coprime n.natAbs (primorial p))).card : ℝ) := by
  by_cases hc0 : 0 ≤ c
  swap
  · refine ⟨2, fun p _ _ => ⟨0, ?_⟩⟩
    have hlhs : c * (((p ^ 2 + 1 : ℕ) : ℝ) * ((Nat.totient (primorial p) : ℝ) / (primorial p : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc0) (by positivity)
    exact hlhs.trans (Nat.cast_nonneg _)
  have hθ₁_pos : 0 < θ₁ := hθ₂.trans hθ₁₂
  set G₁ := certBandG cR cW 2 θ₁
  set G₂ := certBandG cR cW (2 / θ₁) (θ₂ / θ₁)
  set gap : ℝ := G₁ * G₂ - c
  have hgap : 0 < gap := sub_pos.mpr hc
  set M_G : ℝ := max (max G₁ G₂) 1 + 1 / θ₁ + 1
  have hMG_pos : 0 < M_G := by positivity
  set δ : ℝ := min (min (gap / (32 * M_G ^ 2)) (min (G₁ / 4) (G₂ / 4))) (1 / 16)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity))) (by norm_num)
  have hδ_G1 : δ < G₁ := by
    have h1 : δ ≤ G₁ / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith only [h1, hG₁_pos]
  have hδ_G2 : δ < G₂ := by
    have h1 : δ ≤ G₂ / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [h1, hG₂_pos]
  obtain ⟨Y₁, hY₁2, η₁, hη₁_pos, _, hband1⟩ :=
    band_coprime_uniform_lower cR cW hθ₁_pos hθ₁ (by norm_num : (1 : ℝ) < 2) (by norm_num) hδ_pos
  have hr2_pos : 0 < θ₂ / θ₁ := div_pos hθ₂ (hθ₂.trans hθ₁₂)
  have hr2_lt1 : θ₂ / θ₁ < 1 := (div_lt_one (hθ₂.trans hθ₁₂)).mpr hθ₁₂
  have hu2_gt1 : 1 < 2 / θ₁ := (one_lt_div (hθ₂.trans hθ₁₂)).mpr (by linarith)
  obtain ⟨Y₂, hY₂2, η₂, hη₂_pos, _, hband2⟩ :=
    band_coprime_uniform_lower cR cW hr2_pos hr2_lt1 hu2_gt1 hu2 hδ_pos
  obtain ⟨X_m1, hXm1⟩ := Metric.tendsto_atTop.mp (tendsto_prod_one_sub_inv_prime (hθ₂.trans hθ₁₂) hθ₁)
    (θ₁ * δ) (by positivity)
  obtain ⟨X_m2, hXm2⟩ := Metric.tendsto_atTop.mp (tendsto_prod_one_sub_inv_prime hθ₂ hθ₁₂)
    ((θ₂ / θ₁) * δ) (by positivity)
  obtain ⟨X_q2, hXq2⟩ := Metric.tendsto_atTop.mp (tendsto_sum_inv_prime hθ₂ hθ₁₂)
    (Real.log (θ₁ / θ₂) / 2) (div_pos (Real.log_pos ((one_lt_div hθ₂).mpr hθ₁₂)) (by norm_num))
  set η_min : ℝ := min η₁ (θ₁ * η₂)
  have hηmin_pos : 0 < η_min := lt_min hη₁_pos (by positivity)
  set P_req : ℝ := max (max (max Y₁ (Real.exp (Real.log Y₂ / θ₁))) (max X_m1 (max X_m2 X_q2)))
    (max (Real.exp (Real.log (2 / δ) / η_min)) (max (2 / δ) 16))
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt P_req
  refine ⟨P₀, fun p hp _hp_prime => ?_⟩
  have hp_gt : P_req < (p : ℝ) := hP₀.trans_le (by exact_mod_cast hp)
  have hp16 : (16 : ℝ) ≤ (p : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hp_gt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  set y₁ : ℝ := (p : ℝ) ^ θ₁
  set y₂ : ℝ := (p : ℝ) ^ θ₂
  have hy₁_ge : Y₂ ≤ y₁ := by
    have h1 : Real.exp (Real.log Y₂ / θ₁) ≤ (p : ℝ) :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hp_gt.le
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, div_le_iff₀ (hθ₂.trans hθ₁₂)] at hlog
    calc Y₂ = Real.exp (Real.log Y₂) := (Real.exp_log (by linarith only [hY₂2])).symm
      _ ≤ Real.exp (θ₁ * Real.log (p : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hlog])
      _ = y₁ := by simp only [y₁]; rw [Real.rpow_def_of_pos hp_pos, mul_comm]
  have hp_Y1 : Y₁ ≤ (p : ℝ) :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hp_gt.le
  have hy₁_pow_r2 : y₁ ^ (θ₂ / θ₁) = y₂ := by
    simp only [y₁, y₂]
    rw [← Real.rpow_mul hp_pos.le, mul_div_cancel₀ _ (hθ₂.trans hθ₁₂).ne']
  have hy₁_pow_u2 : y₁ ^ (2 / θ₁) = (p : ℝ) ^ (2 : ℝ) := by
    simp only [y₁]
    rw [← Real.rpow_mul hp_pos.le, mul_div_cancel₀ _ (hθ₂.trans hθ₁₂).ne']
  set k₂ : ℕ := ⌊y₂⌋₊
  set k₁ : ℕ := ⌊y₁⌋₊
  have hk₂_le_k₁ : k₂ ≤ k₁ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hp_ge1 hθ₁₂.le)
  have hk₁_le_p : k₁ ≤ p := by
    have h1 : y₁ ≤ (p : ℝ) := by
      calc (p : ℝ) ^ θ₁ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp_ge1 hθ₁.le
        _ = (p : ℝ) := Real.rpow_one _
    exact (Nat.floor_mono h1).trans (by rw [Nat.floor_natCast])
  set Q₁ : ℕ := bandProd k₁ p
  set Q₂ : ℕ := bandProd k₂ k₁
  set Q₃ : ℕ := primorial k₂
  have hprod_N : Q₁ * Q₂ * Q₃ = primorial p := by
    have h1 : Q₃ * Q₂ = primorial k₁ := primorial_mul_bandProd hk₂_le_k₁
    have h2 : primorial k₁ * Q₁ = primorial p := primorial_mul_bandProd hk₁_le_p
    calc Q₁ * Q₂ * Q₃ = (Q₃ * Q₂) * Q₁ := by ring
      _ = primorial k₁ * Q₁ := by rw [h1]
      _ = primorial p := h2
  have h12 : Q₁.Coprime Q₂ := (bandProd_coprime_of_le (le_refl k₁)).symm
  have h13 : Q₁.Coprime Q₃ :=
    (primorial_coprime_bandProd.of_dvd_left (primorial_dvd_primorial hk₂_le_k₁)).symm
  have h23 : Q₂.Coprime Q₃ := primorial_coprime_bandProd.symm
  have hQ₃_pos : 0 < Q₃ := primorial_pos k₂
  have hQ₂_gt1 : 1 < Q₂ := by
    have hp_q2 : X_q2 ≤ (p : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hp_gt.le
    have hd := hXq2 (p : ℝ) hp_q2
    rw [Real.dist_eq, abs_lt] at hd
    have hsum_pos : 0 < ∑ q ∈ (Finset.Ioc k₂ k₁).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
      have hlog_pos : 0 < Real.log (θ₁ / θ₂) := Real.log_pos ((one_lt_div hθ₂).mpr hθ₁₂)
      linarith
    have hne : ((Finset.Ioc k₂ k₁).filter Nat.Prime).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hsum_pos
    obtain ⟨q₀, hq₀⟩ := hne
    have hq₀_p : q₀.Prime := (Finset.mem_filter.mp hq₀).2
    have hq₀_dvd : q₀ ∣ Q₂ := Finset.dvd_prod_of_mem _ hq₀
    have hq₀_le : q₀ ≤ Q₂ := Nat.le_of_dvd (bandProd_pos _ _) hq₀_dvd
    exact lt_of_lt_of_le hq₀_p.one_lt hq₀_le
  set L : ℕ := p ^ 2
  have hL_pos : (0 : ℝ) < (L : ℝ) := by simp only [L]; push_cast; positivity
  have hL16 : (16 : ℝ) ≤ (L : ℝ) := by simp only [L]; push_cast; nlinarith only [hp16]
  have hp_le_L : (p : ℝ) ≤ (L : ℝ) := by simp only [L]; push_cast; nlinarith only [hp16]
  have hδ16 : δ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨X, hX⟩ := exists_center_ge_twoShift_mean (L := L) hQ₂_gt1 hQ₃_pos h12 h13 h23
  refine ⟨(X : ℤ), ?_⟩
  rw [hprod_N] at hX
  have hX_win : (shiftedPosCount (primorial p) X L : ℝ) ≤
      (((Finset.Icc (X : ℤ) ((X : ℤ) + (L : ℕ))).filter
        (fun n : ℤ => Nat.Coprime n.natAbs (primorial p))).card : ℝ) := by
    exact_mod_cast shiftedPosCount_le_int_window (primorial p) X L
  set t_lo : ℕ := ⌊δ * (L : ℝ)⌋₊ + 1
  set t_hi : ℕ := ⌊(1 - δ) * (L : ℝ)⌋₊
  have hL_ge : (p : ℝ) ^ (2 - η_min) ≤ δ * (L : ℝ) := by
    have h1 : Real.exp (Real.log (2 / δ) / η_min) ≤ (p : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hp_gt.le
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, div_le_iff₀ hηmin_pos] at hlog
    have h2 : 2 / δ ≤ (p : ℝ) ^ η_min := by
      calc 2 / δ = Real.exp (Real.log (2 / δ)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (η_min * Real.log (p : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (p : ℝ) ^ η_min := by rw [Real.rpow_def_of_pos hp_pos, mul_comm]
    have hL_eq : (L : ℝ) = (p : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; simp only [L]; push_cast; rfl
    rw [hL_eq, Real.rpow_sub hp_pos, div_le_iff₀ (Real.rpow_pos_of_pos hp_pos η_min)]
    have h3 : (1 : ℝ) ≤ δ * (p : ℝ) ^ η_min := by
      have h' := (div_le_iff₀ hδ_pos).mp h2
      linarith only [h']
    have hp2_pos : 0 < (p : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hp_pos 2
    have hEq : δ * (p : ℝ) ^ (2 : ℝ) * (p : ℝ) ^ η_min = (p : ℝ) ^ (2 : ℝ) * (δ * (p : ℝ) ^ η_min) := by ring
    rw [hEq]
    exact le_mul_of_one_le_right hp2_pos.le h3
  have hsub_mid : (Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁) ⊆
      (Finset.Icc 1 L).filter (fun t => Nat.Coprime t Q₁) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    have hthi_le : t_hi ≤ L := by
      refine Nat.floor_le_of_le ?_
      nlinarith only [hL_pos, hδ_pos]
    exact ⟨⟨by omega, ht.1.2.trans hthi_le⟩, ht.2⟩
  have hA2_mid : ∀ t ∈ (Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁),
      ((L : ℝ) * ((θ₂ / θ₁) * (G₂ - δ))) ≤
        ((coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t) : ℕ) : ℝ) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    have ht_ge : δ * (L : ℝ) ≤ (t : ℝ) := by
      have h1 : δ * (L : ℝ) < (t_lo : ℝ) := by
        simp only [t_lo]; push_cast; exact Nat.lt_floor_add_one _
      exact h1.le.trans (by exact_mod_cast ht.1.1)
    have ht_le : (t : ℝ) ≤ (1 - δ) * (L : ℝ) :=
      (Nat.cast_le.mpr ht.1.2).trans (Nat.floor_le (by nlinarith only [hδ16, hL_pos]))
    have ht_le_L : t ≤ L := by
      have h1 : (t : ℝ) ≤ (L : ℝ) := by nlinarith only [ht_le, hδ_pos, hL_pos]
      exact_mod_cast h1
    have hLt_ge : δ * (L : ℝ) ≤ ((L - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub ht_le_L]; linarith only [ht_le]
    have hy1_lo : y₁ ^ (2 / θ₁ - η₂) ≤ δ * (L : ℝ) := by
      have h1 : y₁ ^ (2 / θ₁ - η₂) = (p : ℝ) ^ (2 - θ₁ * η₂) := by
        simp only [y₁]; rw [← Real.rpow_mul hp_pos.le]
        congr 1; field_simp [hθ₁_pos.ne']
      rw [h1]
      have h2 : 2 - θ₁ * η₂ ≤ 2 - η_min := by
        have hmin := min_le_right η₁ (θ₁ * η₂)
        linarith only [hmin]
      exact (Real.rpow_le_rpow_of_exponent_le hp_ge1 h2).trans hL_ge
    have hy1_hi : (L : ℝ) ≤ y₁ ^ (2 / θ₁) := by
      rw [hy₁_pow_u2, Real.rpow_two]; simp only [L]; push_cast; rfl
    have hQ2_eq : bandProd ⌊y₁ ^ (θ₂ / θ₁)⌋₊ ⌊y₁⌋₊ = Q₂ := by
      rw [hy₁_pow_r2]
    have h1 := hband2 y₁ hy₁_ge (t : ℝ) (hy1_lo.trans ht_ge) ((by exact_mod_cast ht_le_L : (t : ℝ) ≤ (L : ℝ)).trans hy1_hi)
    have h2 := hband2 y₁ hy₁_ge ((L - t : ℕ) : ℝ) (hy1_lo.trans hLt_ge)
      ((by exact_mod_cast Nat.sub_le L t : ((L - t : ℕ) : ℝ) ≤ (L : ℝ)).trans hy1_hi)
    rw [hQ2_eq, Nat.floor_natCast] at h1 h2
    have hδL_pos : 0 < δ * (L : ℝ) := mul_pos hδ_pos hL_pos
    have ht_pos : (0 : ℝ) < (t : ℝ) := hδL_pos.trans_le ht_ge
    have hLt_pos : (0 : ℝ) < ((L - t : ℕ) : ℝ) := hδL_pos.trans_le hLt_ge
    have h1' := (le_div_iff₀ ht_pos).mp h1
    have h2' := (le_div_iff₀ hLt_pos).mp h2
    have hG2_eq : certBandG cR cW (2 / θ₁) (θ₂ / θ₁) = G₂ := rfl
    rw [hG2_eq] at h1' h2'
    have hsum_t : (t : ℝ) + ((L - t : ℕ) : ℝ) = (L : ℝ) := by
      rw [Nat.cast_sub ht_le_L]; ring
    have hEq : (L : ℝ) * ((θ₂ / θ₁) * (G₂ - δ)) =
        (θ₂ / θ₁) * (G₂ - δ) * (t : ℝ) + (θ₂ / θ₁) * (G₂ - δ) * ((L - t : ℕ) : ℝ) := by
      rw [← hsum_t]; ring
    push_cast
    linarith only [h1', h2', hEq]
  have hcard_mid :
      ((1 - δ) * (L : ℝ) - 1) * (θ₁ * (G₁ - δ)) - δ * (L : ℝ) ≤
        (((Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁)).card : ℝ) := by
    have hsplit_card :
        coprimeCountUpTo Q₁ t_hi ≤
          ((Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁)).card +
            ⌊δ * (L : ℝ)⌋₊ := by
      unfold coprimeCountUpTo
      have hcov : (Finset.Icc 1 t_hi).filter (fun t => Nat.Coprime t Q₁) ⊆
          (Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁) ∪
          Finset.Icc 1 ⌊δ * (L : ℝ)⌋₊ := by
        intro t ht
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        by_cases hlt : t ≤ ⌊δ * (L : ℝ)⌋₊
        · exact Or.inr ⟨ht.1.1, hlt⟩
        · exact Or.inl ⟨⟨by omega, ht.1.2⟩, ht.2⟩
      calc ((Finset.Icc 1 t_hi).filter (fun t => Nat.Coprime t Q₁)).card
          ≤ ((Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁) ∪
              Finset.Icc 1 ⌊δ * (L : ℝ)⌋₊).card := Finset.card_le_card hcov
        _ ≤ ((Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁)).card +
              (Finset.Icc 1 ⌊δ * (L : ℝ)⌋₊).card := Finset.card_union_le _ _
        _ ≤ ((Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁)).card + ⌊δ * (L : ℝ)⌋₊ := by
              rw [Nat.card_Icc]; omega
    have hthi_ge : (1 - δ) * (L : ℝ) - 1 ≤ (t_hi : ℝ) := (Nat.sub_one_lt_floor _).le
    have hthi_ge_lo : (p : ℝ) ^ (2 - η₁) ≤ (t_hi : ℝ) := by
      have h1 : (p : ℝ) ^ (2 - η₁) ≤ (p : ℝ) ^ (2 - η_min) :=
        Real.rpow_le_rpow_of_exponent_le hp_ge1 (by
          have hmin := min_le_left η₁ (θ₁ * η₂)
          linarith only [hmin])
      have h2 : δ * (L : ℝ) ≤ (1 - δ) * (L : ℝ) - 1 := by nlinarith only [hδ16, hL16]
      linarith only [h1, hL_ge, h2, hthi_ge]
    have hthi_le_p2 : (t_hi : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := by
      have h1 : (t_hi : ℝ) ≤ (1 - δ) * (L : ℝ) := Nat.floor_le (by nlinarith only [hδ16, hL_pos])
      have hL_eq : (L : ℝ) = (p : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; simp only [L]; push_cast; rfl
      rw [← hL_eq]; nlinarith only [h1, hδ_pos, hL_pos]
    have hQ1_eq : bandProd ⌊(p : ℝ) ^ θ₁⌋₊ ⌊(p : ℝ)⌋₊ = Q₁ := by
      rw [Nat.floor_natCast]
    have hb1 := hband1 (p : ℝ) hp_Y1 (t_hi : ℝ) hthi_ge_lo hthi_le_p2
    rw [hQ1_eq, Nat.floor_natCast] at hb1
    have hthi_pos : (0 : ℝ) < (t_hi : ℝ) := (Real.rpow_pos_of_pos hp_pos _).trans_le hthi_ge_lo
    have hb1' := (le_div_iff₀ hthi_pos).mp hb1
    have hG1_eq : certBandG cR cW 2 θ₁ = G₁ := rfl
    rw [hG1_eq] at hb1'
    have hfl_le : (⌊δ * (L : ℝ)⌋₊ : ℝ) ≤ δ * (L : ℝ) := Nat.floor_le (by positivity)
    have hsplitR : (coprimeCountUpTo Q₁ t_hi : ℝ) ≤
        (((Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁)).card : ℝ) + (⌊δ * (L : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast hsplit_card
    have hG1_nn : 0 ≤ θ₁ * (G₁ - δ) := mul_nonneg hθ₁_pos.le (by linarith only [hδ_G1])
    nlinarith only [hb1', hthi_ge, hfl_le, hsplitR, hG1_nn]
  have hM1 : (Nat.totient Q₁ : ℝ) / (Q₁ : ℝ) ≤ θ₁ * (1 + δ) := by
    rw [totient_bandProd_div]
    have hp_m1 : X_m1 ≤ (p : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hp_gt.le
    have hd := hXm1 (p : ℝ) hp_m1
    rw [Real.dist_eq, abs_lt] at hd
    have hp_fl : ⌊(p : ℝ) ^ (1 : ℝ)⌋₊ = p := by rw [Real.rpow_one, Nat.floor_natCast]
    rw [hp_fl, div_one] at hd
    linarith only [hd.2]
  have hM2 : (Nat.totient Q₂ : ℝ) / (Q₂ : ℝ) ≤ (θ₂ / θ₁) * (1 + δ) := by
    rw [totient_bandProd_div]
    have hp_m2 : X_m2 ≤ (p : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hp_gt.le
    have hd := hXm2 (p : ℝ) hp_m2
    rw [Real.dist_eq, abs_lt] at hd
    linarith only [hd.2]
  have htot_fac :
      (Nat.totient (primorial p) : ℝ) / (primorial p : ℝ) =
        ((Nat.totient Q₁ : ℝ) / (Q₁ : ℝ)) *
        ((Nat.totient Q₂ : ℝ) / (Q₂ : ℝ)) *
        ((Nat.totient Q₃ : ℝ) / (Q₃ : ℝ)) := by
    rw [← hprod_N, Nat.totient_mul (h13.mul_left h23), Nat.totient_mul h12]
    push_cast; ring
  have hsum_lb :
      (((1 - δ) * (L : ℝ) - 1) * (θ₁ * (G₁ - δ)) - δ * (L : ℝ)) *
        ((L : ℝ) * ((θ₂ / θ₁) * (G₂ - δ))) ≤
      ((∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t Q₁),
          (coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t)) : ℕ) : ℝ) := by
    have h1 : ∑ t ∈ (Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁),
          ((coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t) : ℕ) : ℝ) ≤
        ((∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t Q₁),
          (coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t)) : ℕ) : ℝ) := by
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_mid fun _ _ _ =>
        add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : (((Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁)).card : ℝ) *
          ((L : ℝ) * ((θ₂ / θ₁) * (G₂ - δ))) ≤
        ∑ t ∈ (Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁),
          ((coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t) : ℕ) : ℝ) := by
      calc (((Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁)).card : ℝ) *
              ((L : ℝ) * ((θ₂ / θ₁) * (G₂ - δ)))
          = ∑ _t ∈ (Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁),
              ((L : ℝ) * ((θ₂ / θ₁) * (G₂ - δ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ (Finset.Icc t_lo t_hi).filter (fun t => Nat.Coprime t Q₁),
              ((coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t) : ℕ) : ℝ) :=
            Finset.sum_le_sum hA2_mid
    have hfac2_nn : 0 ≤ (L : ℝ) * ((θ₂ / θ₁) * (G₂ - δ)) :=
      mul_nonneg hL_pos.le (mul_nonneg (div_nonneg hθ₂.le hθ₁_pos.le) (by linarith only [hδ_G2]))
    exact (mul_le_mul_of_nonneg_right hcard_mid hfac2_nn).trans (h2.trans h1)
  have htotQ3_nn : 0 ≤ (Nat.totient Q₃ : ℝ) / (Q₃ : ℝ) := by positivity
  have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  have hp_2d : 2 / δ ≤ (p : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hp_gt.le
  have h2_le_δL : 2 ≤ δ * (L : ℝ) :=
    mul_comm (L : ℝ) δ ▸ (div_le_iff₀ hδ_pos).mp (hp_2d.trans hp_le_L)
  have hL_ratio : (1 - δ) * ((L + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
    push_cast; linarith only [h2_le_δL, hδ_pos]
  have h1_le_δL : 1 ≤ δ * (L : ℝ) := by linarith only [h2_le_δL]
  have hδ_gap : δ * (32 * M_G ^ 2) ≤ G₁ * G₂ - c := by
    have hδ_le : δ ≤ gap / (32 * M_G ^ 2) := (min_le_left _ _).trans (min_le_left _ _)
    exact (le_div_iff₀ (by positivity)).mp hδ_le
  have hfinal_step :
      c * (((L + 1 : ℕ) : ℝ) * (((Nat.totient Q₁ : ℝ) / (Q₁ : ℝ)) * ((Nat.totient Q₂ : ℝ) / (Q₂ : ℝ)))) ≤
        ((((1 - δ) * (L : ℝ) - 1) * (θ₁ * (G₁ - δ)) - δ * (L : ℝ)) *
          ((L : ℝ) * ((θ₂ / θ₁) * (G₂ - δ)))) / ((L + 1 : ℕ) : ℝ) :=
    twoShift_algebra_core hθ₁_pos hθ₂ hG₁_pos hc0 hδ_pos (min_le_right _ _) hδ_G1 hδ_G2
      rfl hδ_gap hL_pos hL1_pos hL_ratio h1_le_δL (by positivity) hM1 hM2
  have hmul_Q3 := mul_le_mul_of_nonneg_right hfinal_step htotQ3_nn
  have hlhs_eq :
      c * (((L + 1 : ℕ) : ℝ) * (((Nat.totient Q₁ : ℝ) / (Q₁ : ℝ)) * ((Nat.totient Q₂ : ℝ) / (Q₂ : ℝ)))) *
        ((Nat.totient Q₃ : ℝ) / (Q₃ : ℝ)) =
      c * (((L + 1 : ℕ) : ℝ) * ((Nat.totient (primorial p) : ℝ) / (primorial p : ℝ))) := by
    rw [htot_fac]; ring
  have hrhs_eq :
      ((((1 - δ) * (L : ℝ) - 1) * (θ₁ * (G₁ - δ)) - δ * (L : ℝ)) *
        ((L : ℝ) * ((θ₂ / θ₁) * (G₂ - δ)))) / ((L + 1 : ℕ) : ℝ) *
        ((Nat.totient Q₃ : ℝ) / (Q₃ : ℝ)) =
      ((Nat.totient Q₃ : ℝ) / ((Q₃ : ℝ) * ((L + 1 : ℕ) : ℝ))) *
        ((((1 - δ) * (L : ℝ) - 1) * (θ₁ * (G₁ - δ)) - δ * (L : ℝ)) *
          ((L : ℝ) * ((θ₂ / θ₁) * (G₂ - δ)))) := by ring
  rw [hlhs_eq, hrhs_eq] at hmul_Q3
  have hQ3_fac_nn : 0 ≤ (Nat.totient Q₃ : ℝ) / ((Q₃ : ℝ) * ((L + 1 : ℕ) : ℝ)) := by positivity
  exact hmul_Q3.trans ((mul_le_mul_of_nonneg_left hsum_lb hQ3_fac_nn).trans (hX.trans hX_win))

end GranvilleLumley
