module

public import GranvilleLumley.CertInterface
public import GranvilleLumley.SmoothRoughBase

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

open Finset Filter MeasureTheory Real Topology
open scoped Classical

namespace GranvilleLumley

@[expose] noncomputable def smoothDens (z s : ℝ) : ℝ :=
  (psiSmooth (z ^ s) z : ℝ) / z ^ s

lemma smoothDens_nonneg {z s : ℝ} (hz : 0 < z) : 0 ≤ smoothDens z s :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hz s).le

lemma smoothDens_le_one {z s : ℝ} (hz : 0 < z) : smoothDens z s ≤ 1 := by
  unfold smoothDens psiSmooth
  have hpos : 0 < z ^ s := Real.rpow_pos_of_pos hz s
  rw [div_le_one hpos]
  have h1 : ((Finset.Icc 1 ⌊z ^ s⌋₊).filter
      (fun n => ∀ q : ℕ, q.Prime → q ∣ n → (q : ℝ) ≤ z)).card ≤ (Finset.Icc 1 ⌊z ^ s⌋₊).card :=
    Finset.card_filter_le _ _
  have h2 : (Finset.Icc 1 ⌊z ^ s⌋₊).card ≤ ⌊z ^ s⌋₊ := by
    rw [Nat.card_Icc]; omega
  have h3 : (((Finset.Icc 1 ⌊z ^ s⌋₊).filter
      (fun n => ∀ q : ℕ, q.Prime → q ∣ n → (q : ℝ) ≤ z)).card : ℝ) ≤ (⌊z ^ s⌋₊ : ℝ) := by
    exact_mod_cast h1.trans h2
  exact h3.trans (Nat.floor_le hpos.le)

lemma smoothDens_base {z a s : ℝ} (hz : 1 ≤ z) (_ha : 0 < a) (has : a ≤ s) (hs1 : s ≤ 1) :
    1 - z ^ (-a) ≤ smoothDens z s := by
  have hz_pos : 0 < z := by linarith
  have hzs_pos : 0 < z ^ s := Real.rpow_pos_of_pos hz_pos s
  have hzs_le : z ^ s ≤ z := by
    calc z ^ s ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz hs1
      _ = z := Real.rpow_one z
  unfold smoothDens
  rw [psiSmooth_eq_floor_of_le hzs_pos.le hzs_le]
  have hfl : z ^ s - 1 ≤ (⌊z ^ s⌋₊ : ℝ) := (Nat.sub_one_lt_floor (z ^ s)).le
  have hza_le : z ^ a ≤ z ^ s := Real.rpow_le_rpow_of_exponent_le hz has
  have hinv_le : (z ^ s)⁻¹ ≤ (z ^ a)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hz_pos a) hza_le
  have hneg : z ^ (-a) = (z ^ a)⁻¹ := Real.rpow_neg hz_pos.le a
  rw [hneg, le_div_iff₀ hzs_pos]
  have h1 : (1 - (z ^ a)⁻¹) * z ^ s = z ^ s - (z ^ a)⁻¹ * z ^ s := by ring
  have h2 : 1 ≤ (z ^ a)⁻¹ * z ^ s := by
    rw [← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hz_pos a)]
    exact hza_le
  linarith

lemma smoothDens_sum_le {z s : ℝ} (hz : 2 ≤ z) (hs : 1 ≤ s) :
    ∑ q ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime,
        (Real.log (q : ℝ) / ((q : ℝ) * Real.log z)) *
          smoothDens z (s - Real.log (q : ℝ) / Real.log z) ≤
      s * smoothDens z s := by
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hzs_ge1 : 1 ≤ z ^ s := Real.one_le_rpow (by linarith) (by linarith)
  have hzs_pos : 0 < z ^ s := by linarith
  have hineq := psiSmooth_log_ineq hzs_ge1 (by linarith : 1 ≤ z)
  rw [Real.log_rpow hz_pos] at hineq
  have hden_pos : 0 < z ^ s * Real.log z := mul_pos hzs_pos hlogz_pos
  have hdiv : (∑ q ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime,
      Real.log (q : ℝ) * (psiSmooth (z ^ s / (q : ℝ)) z : ℝ)) / (z ^ s * Real.log z) ≤
      ((psiSmooth (z ^ s) z : ℝ) * (s * Real.log z)) / (z ^ s * Real.log z) :=
    div_le_div_of_nonneg_right hineq hden_pos.le
  have hrhs : ((psiSmooth (z ^ s) z : ℝ) * (s * Real.log z)) / (z ^ s * Real.log z) =
      s * smoothDens z s := by
    unfold smoothDens
    field_simp
  rw [hrhs, Finset.sum_div] at hdiv
  refine le_trans ?_ hdiv
  refine Finset.sum_le_sum fun q hq => ?_
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.pos
  have hpow : z ^ (s - Real.log (q : ℝ) / Real.log z) = z ^ s / (q : ℝ) := by
    rw [Real.rpow_sub hz_pos]
    congr 1
    rw [Real.rpow_def_of_pos hz_pos, mul_div_cancel₀ _ hlogz_pos.ne', Real.exp_log hq_pos]
  unfold smoothDens
  rw [hpow]
  have hne : z ^ s ≠ 0 := hzs_pos.ne'
  have hneL : Real.log z ≠ 0 := hlogz_pos.ne'
  have hneq : (q : ℝ) ≠ 0 := hq_pos.ne'
  exact le_of_eq (by field_simp)

lemma riemann_sum_lip_ge {g : ℝ → ℝ} {L a b : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hab : a ≤ b) (hN : 0 < N)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x - g y| ≤ L * |x - y|) :
    (∫ t in a..b, g t) - L * ((b - a) ^ 2 / (N : ℝ)) ≤
      ∑ i ∈ Finset.range N, ((b - a) / (N : ℝ)) * g (a + (i : ℝ) * ((b - a) / (N : ℝ))) := by
  set h := (b - a) / (N : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsplit : ∀ m : ℕ, m ≤ N →
      ∫ t in a..(a + (m : ℝ) * h), g t =
        ∑ i ∈ Finset.range m, ∫ t in (a + (i : ℝ) * h)..(a + ((i + 1 : ℕ) : ℝ) * h), g t := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hr1 : a ≤ a + (r : ℝ) * h := by nlinarith
      have hr2 : a + (r : ℝ) * h ≤ a + ((r + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
      have hr3 : a + ((r + 1 : ℕ) : ℝ) * h ≤ b := by
        have hle : ((r + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
        have : ((r + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hle hh_nn
        have hNh : (N : ℝ) * h = b - a := by simp only [h]; field_simp
        linarith
      exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := a) (b := a + (r : ℝ) * h) (c := a + ((r + 1 : ℕ) : ℝ) * h)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr1).mpr
          (hcont.mono (Set.Icc_subset_Icc le_rfl (hr2.trans hr3))).integrableOn_Icc)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr2).mpr
          (hcont.mono (Set.Icc_subset_Icc hr1 hr3)).integrableOn_Icc)).symm
  have hb_eq : a + (N : ℝ) * h = b := by simp only [h]; field_simp; ring
  have htot := hsplit N le_rfl
  rw [hb_eq] at htot
  rw [htot]
  have hbin : ∀ i ∈ Finset.range N,
      ∫ t in (a + (i : ℝ) * h)..(a + ((i + 1 : ℕ) : ℝ) * h), g t ≤
        h * g (a + (i : ℝ) * h) + L * h ^ 2 := by
    intro i hi
    have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
    have hlo : a ≤ a + (i : ℝ) * h := by nlinarith
    have hstep : a + (i : ℝ) * h ≤ a + ((i + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hhi : a + ((i + 1 : ℕ) : ℝ) * h ≤ b := by
      have hle : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN
      have : ((i + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hle hh_nn
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hstep
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hstep).mpr
        (hcont.mono (Set.Icc_subset_Icc hlo hhi)).integrableOn_Icc)
      (intervalIntegrable_const (c := g (a + (i : ℝ) * h) + L * h))
      fun t ht => by
        have ht_in : t ∈ Set.Icc a b := ⟨hlo.trans ht.1, ht.2.trans hhi⟩
        have hl_in : a + (i : ℝ) * h ∈ Set.Icc a b := ⟨hlo, hstep.trans hhi⟩
        have h1 := hlip t ht_in _ hl_in
        have habs : |t - (a + (i : ℝ) * h)| ≤ h := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
          push_cast at ht ⊢; linarith [ht.2]
        have h2 : g t - g (a + (i : ℝ) * h) ≤ L * h :=
          (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left habs hL))
        linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hdiff : a + ((i + 1 : ℕ) : ℝ) * h - (a + (i : ℝ) * h) = h := by push_cast; ring
    rw [hdiff] at hmono
    linarith
  have hsum := Finset.sum_le_sum hbin
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hLh : (N : ℝ) * (L * h ^ 2) = L * ((b - a) ^ 2 / (N : ℝ)) := by
    simp only [h]; field_simp
  linarith

private lemma smooth_integral_split (cR : SmoothCert) {u δ : ℝ}
    (hu1 : 1 ≤ u) (hδ_pos : 0 < δ) (hδ_lt_quarter : δ ≤ 1 / 4) :
    u * cR.R u - δ * (cR.R u + cR.lipConst * δ) - δ ^ 2 ≤
      ∫ t in δ..(1 - δ ^ 2), cR.R (u - t) := by
  have hR_int := cR.R_int_le u hu1
  have hchg : ∫ t in (0 : ℝ)..1, cR.R (u - t) = ∫ t in (u - 1)..u, cR.R t := by
    have h1 := intervalIntegral.integral_comp_sub_left (f := cR.R) u (a := (0 : ℝ)) (b := (1 : ℝ))
    rw [sub_zero] at h1
    exact h1
  have hcont_ut : Continuous (fun t => cR.R (u - t)) :=
    cR.R_cont.comp (continuous_const.sub continuous_id)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_ut.intervalIntegrable (μ := volume) 0 δ)
    (hcont_ut.intervalIntegrable (μ := volume) δ (1 - δ ^ 2))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_ut.intervalIntegrable (μ := volume) 0 (1 - δ ^ 2))
    (hcont_ut.intervalIntegrable (μ := volume) (1 - δ ^ 2) 1)
  have hhead : ∫ t in (0 : ℝ)..δ, cR.R (u - t) ≤ δ * (cR.R u + cR.lipConst * δ) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hδ_pos.le
      (hcont_ut.intervalIntegrable (μ := volume) 0 δ)
      (intervalIntegrable_const (c := cR.R u + cR.lipConst * δ)) fun t ht => by
        have h1 := cR.R_lip (u - t) u (by linarith only [hu1, ht.2, hδ_lt_quarter]) (by linarith only [hu1])
        have h2 : |u - t - u| ≤ δ := by
          rw [show u - t - u = -t by ring, abs_neg, abs_of_nonneg ht.1]; exact ht.2
        have h3 : cR.R (u - t) - cR.R u ≤ cR.lipConst * δ :=
          (le_abs_self (cR.R (u - t) - cR.R u)).trans (h1.trans (mul_le_mul_of_nonneg_left h2 cR.lipConst_nonneg))
        linarith only [h3]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono
  have htail : ∫ t in (1 - δ ^ 2)..1, cR.R (u - t) ≤ δ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith only [sq_nonneg δ])
      (hcont_ut.intervalIntegrable (μ := volume) (1 - δ ^ 2) 1)
      (intervalIntegrable_const (c := (1 : ℝ))) fun t ht => by
        have hut0 : 0 ≤ u - t := by linarith only [hu1, ht.2]
        by_cases h1 : 1 ≤ u - t
        · exact (cR.R_anti (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr hut0) h1).trans
            (cR.R_le_one 1 ⟨by norm_num, le_rfl⟩)
        · exact cR.R_le_one _ ⟨hut0, le_of_not_ge h1⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
    linarith only [hmono]
  linarith only [hR_int, hchg, hsp1, hsp2, hhead, htail]

private lemma smooth_deficit_contradiction {u δ L C₁ E_k D₀ η η₁ Ru Su S0 Sbins Iab sub_err : ℝ}
    (hu1 : 1 ≤ u) (hu9 : u ≤ 9) (hδ_pos : 0 < δ) (hδ_lt_quarter : δ ≤ 1 / 4)
    (hL_nn : 0 ≤ L) (hC₁_def : C₁ = 4 * L + 10)
    (hEk_nn : 0 ≤ E_k) (hEk_le1 : E_k ≤ 1)
    (hη₁_pos : 0 < η₁) (hη₁_le_η : η₁ ≤ η / 64) (hη₁_le_δ : η₁ ≤ δ ^ 2 / 4)
    (hRu_le1 : Ru ≤ 1) (hsub_le : sub_err ≤ δ ^ 2)
    (hsum_split : S0 + Sbins ≤ u * Su)
    (hP₀_lb : (δ - δ ^ 2) * Ru + (δ + η₁) * D₀ - 2 * η₁ ≤ S0)
    (hbins_lb : Iab - L * sub_err - (1 - δ) * E_k - 3 * η₁ ≤ Sbins)
    (hint_total : u * Ru - δ * (Ru + L * δ) - δ ^ 2 ≤ Iab)
    (hu_lt : Su - Ru < D₀ + η₁)
    (hlt : D₀ < -(E_k + C₁ * δ ^ 2 + (η - η₁))) : False := by
  have hR_d2 : δ ^ 2 * Ru ≤ δ ^ 2 := mul_le_of_le_one_right (sq_nonneg δ) hRu_le1
  have h_u_lt : u * (Su - Ru) < u * (D₀ + η₁) := mul_lt_mul_of_pos_left hu_lt (by linarith only [hu1])
  have hcomb : (u - δ - η₁) * D₀ ≥
      -(1 - δ) * E_k - (L + 3) * δ ^ 2 - L * sub_err - 5 * η₁ - u * η₁ := by
    linarith only [hsum_split, hP₀_lb, hbins_lb, hint_total, hR_d2, h_u_lt, sq_nonneg δ]
  have hcoeff_ge : 1 / 2 ≤ u - δ - η₁ := by nlinarith only [hu1, hδ_pos, hδ_lt_quarter, hη₁_le_δ]
  have hEk_comp : (1 - δ) * E_k ≤ (u - δ - η₁) * E_k + η₁ * E_k := by
    nlinarith only [hu1, hEk_nn]
  have h1 : (u - δ - η₁) * D₀ < -(u - δ - η₁) * (E_k + C₁ * δ ^ 2 + (η - η₁)) := by
    have hmul := mul_lt_mul_of_pos_left hlt (by linarith only [hcoeff_ge] : 0 < u - δ - η₁)
    linarith only [hmul]
  have h2 : (L + 3) * δ ^ 2 + L * sub_err ≤ (2 * L + 3) * δ ^ 2 := by
    nlinarith only [hsub_le, hL_nn]
  have h3 : (2 * L + 3) * δ ^ 2 ≤ (u - δ - η₁) * C₁ * δ ^ 2 := by
    have hhalf : 2 * L + 3 ≤ (1 / 2) * C₁ := by linarith only [hC₁_def, hL_nn]
    have hC₁_nn : 0 ≤ C₁ := by linarith only [hC₁_def, hL_nn]
    exact mul_le_mul_of_nonneg_right (hhalf.trans (mul_le_mul_of_nonneg_right hcoeff_ge hC₁_nn)) (sq_nonneg δ)
  have h4 : (5 + u) * η₁ + η₁ * E_k ≤ (u - δ - η₁) * (η - η₁) := by
    nlinarith only [hu9, hEk_le1, hcoeff_ge, hη₁_le_η, hη₁_pos]
  linarith only [hcomb, hEk_comp, h1, h2, h3, h4]

private lemma smooth_bins_lower (cR : SmoothCert) {z u δ kδ E_k η₁ : ℝ} {N_sub : ℕ}
    (hz2 : 2 ≤ z) (hu1 : 1 ≤ u) (hu_le : u ≤ kδ + δ)
    (hδ_pos : 0 < δ) (hδ_lt_quarter : δ ≤ 1 / 4) (hNsub_pos : 0 < N_sub)
    (hEk_nn : 0 ≤ E_k) (hη₁_pos : 0 < η₁)
    (h_ih : ∀ s ∈ Set.Icc (δ ^ 2) kδ, cR.R s - E_k ≤ smoothDens z s)
    (hZb : ∀ i ∈ Finset.range N_sub,
      ((1 - δ ^ 2 - δ) / (N_sub : ℝ)) - η₁ / (N_sub : ℝ) ≤
        (∑ q ∈ (Finset.Ioc ⌊z ^ (δ + (i : ℝ) * ((1 - δ ^ 2 - δ) / (N_sub : ℝ)))⌋₊
            ⌊z ^ (δ + ((i + 1 : ℕ) : ℝ) * ((1 - δ ^ 2 - δ) / (N_sub : ℝ)))⌋₊).filter Nat.Prime,
          Real.log (q : ℝ) / (q : ℝ)) / Real.log z) :
    (∫ t in δ..(1 - δ ^ 2), cR.R (u - t)) -
      cR.lipConst * (((1 - δ ^ 2) - δ) ^ 2 / (N_sub : ℝ)) - (1 - δ) * E_k - 3 * η₁ ≤
      ∑ i ∈ Finset.range N_sub,
        ∑ q ∈ (Finset.Ioc ⌊z ^ (δ + (i : ℝ) * ((1 - δ ^ 2 - δ) / (N_sub : ℝ)))⌋₊
            ⌊z ^ (δ + ((i + 1 : ℕ) : ℝ) * ((1 - δ ^ 2 - δ) / (N_sub : ℝ)))⌋₊).filter Nat.Prime,
          (Real.log (q : ℝ) / ((q : ℝ) * Real.log z)) *
            smoothDens z (u - Real.log (q : ℝ) / Real.log z) := by
  have hz_pos : 0 < z := by linarith only [hz2]
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith only [hz2])
  set a_bin : ℝ := δ
  set b_bin : ℝ := 1 - δ ^ 2
  have hab_bin : a_bin < b_bin := by nlinarith only [hδ_pos, hδ_lt_quarter]
  set h_bin : ℝ := (b_bin - a_bin) / (N_sub : ℝ)
  have hh_bin_pos : 0 < h_bin := div_pos (sub_pos.mpr hab_bin) (by positivity)
  let Pbin : ℕ → Finset ℕ := fun i =>
    (Finset.Ioc ⌊z ^ (a_bin + (i : ℝ) * h_bin)⌋₊
      ⌊z ^ (a_bin + ((i + 1 : ℕ) : ℝ) * h_bin)⌋₊).filter Nat.Prime
  let term : ℕ → ℝ := fun q =>
    (Real.log (q : ℝ) / ((q : ℝ) * Real.log z)) *
      smoothDens z (u - Real.log (q : ℝ) / Real.log z)
  have hbin_each : ∀ i ∈ Finset.range N_sub,
      (h_bin - η₁ / (N_sub : ℝ)) *
        max 0 (cR.R (u - (a_bin + (i : ℝ) * h_bin)) - E_k) ≤
      ∑ q ∈ Pbin i, term q := by
    intro i hi
    have hsum_i := hZb i hi
    have hq_lb : ∀ q ∈ Pbin i,
        max 0 (cR.R (u - (a_bin + (i : ℝ) * h_bin)) - E_k) ≤
        smoothDens z (u - Real.log (q : ℝ) / Real.log z) := by
      intro q hq
      refine max_le (smoothDens_nonneg hz_pos) ?_
      simp only [Pbin, Finset.mem_filter, Finset.mem_Ioc] at hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.2.pos
      have hq_gt : z ^ (a_bin + (i : ℝ) * h_bin) < (q : ℝ) :=
        (Nat.floor_lt (by positivity)).mp hq.1.1
      have hq_le : (q : ℝ) ≤ z ^ (a_bin + ((i + 1 : ℕ) : ℝ) * h_bin) :=
        (Nat.cast_le.mpr hq.1.2).trans (Nat.floor_le (by positivity))
      set t := Real.log (q : ℝ) / Real.log z
      have ht_lo : a_bin + (i : ℝ) * h_bin < t := by
        have hlg := Real.log_lt_log (Real.rpow_pos_of_pos hz_pos _) hq_gt
        rw [Real.log_rpow hz_pos] at hlg
        rw [show t = Real.log (q : ℝ) / Real.log z from rfl, lt_div_iff₀ hlogz_pos]
        linarith only [hlg]
      have ht_hi : t ≤ a_bin + ((i + 1 : ℕ) : ℝ) * h_bin := by
        have hlg := Real.log_le_log hq_pos hq_le
        rw [Real.log_rpow hz_pos] at hlg
        rw [show t = Real.log (q : ℝ) / Real.log z from rfl, div_le_iff₀ hlogz_pos]
        linarith only [hlg]
      have ht_le_b : a_bin + ((i + 1 : ℕ) : ℝ) * h_bin ≤ b_bin := by
        have hiN : ((i + 1 : ℕ) : ℝ) ≤ (N_sub : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi)
        have hmul : ((i + 1 : ℕ) : ℝ) * h_bin ≤ (N_sub : ℝ) * h_bin :=
          mul_le_mul_of_nonneg_right hiN hh_bin_pos.le
        have hNh : (N_sub : ℝ) * h_bin = b_bin - a_bin := by simp only [h_bin]; field_simp
        linarith only [hmul, hNh]
      have hut_ge : δ ^ 2 ≤ u - t := by
        simp only [b_bin] at ht_le_b; linarith only [hu1, ht_hi, ht_le_b]
      have hut_le : u - t ≤ kδ := by
        have ht_ge_δ : δ ≤ t := by
          have hle : a_bin ≤ a_bin + (i : ℝ) * h_bin := le_add_of_nonneg_right (by positivity)
          linarith only [hle, ht_lo]
        linarith only [hu_le, ht_ge_δ]
      have hih_q := h_ih (u - t) ⟨hut_ge, hut_le⟩
      have hR_anti : cR.R (u - (a_bin + (i : ℝ) * h_bin)) ≤ cR.R (u - t) :=
        cR.R_anti
          (Set.mem_Ici.mpr (by linarith only [hut_ge, sq_nonneg δ]))
          (Set.mem_Ici.mpr (by linarith only [hut_ge, ht_lo, sq_nonneg δ]))
          (by linarith only [ht_lo])
      linarith only [hih_q, hR_anti]
    calc (h_bin - η₁ / (N_sub : ℝ)) *
            max 0 (cR.R (u - (a_bin + (i : ℝ) * h_bin)) - E_k)
        ≤ ((∑ q ∈ Pbin i, Real.log (q : ℝ) / (q : ℝ)) / Real.log z) *
            max 0 (cR.R (u - (a_bin + (i : ℝ) * h_bin)) - E_k) :=
          mul_le_mul_of_nonneg_right hsum_i (le_max_left _ _)
      _ ≤ ∑ q ∈ Pbin i, term q := by
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_le_sum fun q hq => ?_
          have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
          have hcoeff_nn : 0 ≤ Real.log (q : ℝ) / ((q : ℝ) * Real.log z) :=
            div_nonneg (Real.log_nonneg (by linarith only [hq2])) (by positivity)
          rw [div_div]
          exact mul_le_mul_of_nonneg_left (hq_lb q hq) hcoeff_nn
  have hsum_bins := Finset.sum_le_sum hbin_each
  have hriem := riemann_sum_lip_ge (g := fun t => cR.R (u - t))
    cR.lipConst_nonneg hab_bin.le hNsub_pos
    (cR.R_cont.comp (continuous_const.sub continuous_id)).continuousOn
    fun x hx y hy => by
      have hx0 : 0 ≤ u - x := by simp only [b_bin] at hx; linarith only [hu1, hx.2, sq_nonneg δ]
      have hy0 : 0 ≤ u - y := by simp only [b_bin] at hy; linarith only [hu1, hy.2, sq_nonneg δ]
      have hlip := cR.R_lip (u - x) (u - y) hx0 hy0
      have heq : |(u - x) - (u - y)| = |x - y| := by
        rw [show (u - x) - (u - y) = -(x - y) by ring, abs_neg]
      rwa [heq] at hlip
  have hpoint : ∀ i ∈ Finset.range N_sub,
      h_bin * cR.R (u - (a_bin + (i : ℝ) * h_bin)) - h_bin * E_k - η₁ / (N_sub : ℝ) ≤
      (h_bin - η₁ / (N_sub : ℝ)) *
        max 0 (cR.R (u - (a_bin + (i : ℝ) * h_bin)) - E_k) := by
    intro i hi
    have hval_le1 : max 0 (cR.R (u - (a_bin + (i : ℝ) * h_bin)) - E_k) ≤ 1 := by
      refine max_le (by norm_num) ?_
      have hle_b : a_bin + (i : ℝ) * h_bin ≤ b_bin := by
        have hiN : (i : ℝ) ≤ (N_sub : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
        have hNh : (N_sub : ℝ) * h_bin = b_bin - a_bin := by simp only [h_bin]; field_simp
        have hmul : (i : ℝ) * h_bin ≤ (N_sub : ℝ) * h_bin :=
          mul_le_mul_of_nonneg_right hiN hh_bin_pos.le
        linarith only [hmul, hNh]
      have harg0 : 0 ≤ u - (a_bin + (i : ℝ) * h_bin) := by
        simp only [b_bin] at hle_b; linarith only [hu1, hle_b, sq_nonneg δ]
      have hR1 : cR.R (u - (a_bin + (i : ℝ) * h_bin)) ≤ 1 := by
        by_cases hge1 : 1 ≤ u - (a_bin + (i : ℝ) * h_bin)
        · exact (cR.R_anti (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr harg0) hge1).trans
            (cR.R_le_one 1 ⟨by norm_num, le_rfl⟩)
        · exact cR.R_le_one _ ⟨harg0, le_of_not_ge hge1⟩
      linarith only [hR1, hEk_nn]
    have hge_diff : cR.R (u - (a_bin + (i : ℝ) * h_bin)) - E_k ≤
        max 0 (cR.R (u - (a_bin + (i : ℝ) * h_bin)) - E_k) := le_max_right _ _
    nlinarith only [hval_le1, hge_diff, hh_bin_pos, show 0 ≤ η₁ / (N_sub : ℝ) by positivity]
  have hsum_pt := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_pt
  have hNh_eq : (N_sub : ℝ) * (h_bin * E_k) = (b_bin - a_bin) * E_k := by
    simp only [h_bin]; field_simp
  have hNη_eq : (N_sub : ℝ) * (η₁ / (N_sub : ℝ)) = η₁ := by field_simp
  have hba_le : b_bin - a_bin ≤ 1 - δ := by simp only [a_bin, b_bin]; linarith only [sq_nonneg δ]
  have hbaE : (b_bin - a_bin) * E_k ≤ (1 - δ) * E_k :=
    mul_le_mul_of_nonneg_right hba_le hEk_nn
  linarith only [hsum_bins, hsum_pt, hriem, hNh_eq, hNη_eq, hbaE, hη₁_pos]

theorem smooth_uniform_lower (cR : SmoothCert) {s₀ ε : ℝ}
    (hs₀ : 0 < s₀) (_hs₀1 : s₀ < 1) (hε : 0 < ε) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z → ∀ s ∈ Set.Icc s₀ 9,
      cR.R s - ε ≤ smoothDens z s := by
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  set C₁ : ℝ := 4 * cR.lipConst + 10
  have hC₁_pos : 0 < C₁ := by linarith [cR.lipConst_nonneg]
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (max (1 / s₀) (20 * C₁ / ε')) 4)
  have hM4 : 4 ≤ M := by
    have : (4 : ℝ) < (M : ℝ) := (le_max_right _ _).trans_lt hM_gt
    exact_mod_cast this.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set δ : ℝ := 1 / (M : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_quarter : δ ≤ 1 / 4 := by
    rw [show δ = 1 / (M : ℝ) from rfl, one_div_le_one_div hM_pos (by norm_num)]
    exact_mod_cast hM4
  have hδ_sq_lt_s₀ : δ ^ 2 < s₀ := by
    have h1 : 1 / s₀ < (M : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hM_gt
    have h2 : δ < s₀ := by
      rw [show δ = 1 / (M : ℝ) from rfl, div_lt_iff₀ hM_pos]
      have := (div_lt_iff₀ hs₀).mp h1
      linarith
    have h3 : δ ^ 2 < δ := by nlinarith
    exact h3.trans h2
  have h9MC₁ : ((9 * M : ℕ) : ℝ) * C₁ * δ ^ 2 < ε' / 2 := by
    have h1 : 20 * C₁ / ε' < (M : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hM_gt
    have h2 : 20 * C₁ < ε' * (M : ℝ) := by linarith [(div_lt_iff₀ hε'_pos).mp h1]
    have hEq : ((9 * M : ℕ) : ℝ) * C₁ * δ ^ 2 = 9 * C₁ / (M : ℝ) := by
      simp only [δ]; push_cast; field_simp
    rw [hEq, div_lt_iff₀ hM_pos]
    linarith
  have hind : ∀ k : ℕ, k ≤ 9 * M → ∀ η : ℝ, 0 < η →
      ∃ Z : ℝ, 2 ≤ Z ∧ ∀ z : ℝ, Z ≤ z → ∀ s ∈ Set.Icc (δ ^ 2) ((k : ℝ) * δ),
        cR.R s - (k : ℝ) * C₁ * δ ^ 2 - η ≤ smoothDens z s := by
    intro k hk
    induction k with
    | zero =>
      intro η _
      refine ⟨2, le_rfl, fun z _ s hs => ?_⟩
      exfalso; have := hs.1.trans hs.2; simp at this; nlinarith
    | succ k ih =>
      intro η hη
      by_cases hk1 : k + 1 ≤ M
      ·
        obtain ⟨Z, hZ⟩ := exists_nat_gt (Real.exp (Real.log (1 / η) / (δ ^ 2)))
        refine ⟨max (Z : ℝ) 2, le_max_right _ _, fun z hz s hs => ?_⟩
        have hz2 : 2 ≤ z := (le_max_right _ _).trans hz
        have hs1 : s ≤ 1 := by
          have hle : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk1
          have hmul : ((k + 1 : ℕ) : ℝ) * δ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_right hle hδ_pos.le
          have hMd : (M : ℝ) * δ = 1 := by simp only [δ]; field_simp
          push_cast at hmul hs ⊢
          linarith [hs.2]
        have hbase := smoothDens_base (z := z) (by linarith) (sq_pos_of_pos hδ_pos) hs.1 hs1
        have hR1 : cR.R s ≤ 1 := cR.R_le_one s ⟨(sq_nonneg δ).trans hs.1, hs1⟩
        have hsmall : z ^ (-(δ ^ 2)) ≤ η := by
          have hzZ : Real.exp (Real.log (1 / η) / (δ ^ 2)) < z := hZ.trans_le ((le_max_left _ _).trans hz)
          have hlog : Real.log (1 / η) / (δ ^ 2) ≤ Real.log z := by
            have := Real.log_le_log (Real.exp_pos _) hzZ.le
            rwa [Real.log_exp] at this
          have hmul : Real.log (1 / η) ≤ δ ^ 2 * Real.log z := by
            have := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hlog
            linarith
          have hz_pos : 0 < z := by linarith
          have h1 : 1 / η ≤ z ^ (δ ^ 2) := by
            calc 1 / η = Real.exp (Real.log (1 / η)) := (Real.exp_log (by positivity)).symm
              _ ≤ Real.exp (δ ^ 2 * Real.log z) := Real.exp_le_exp.mpr hmul
              _ = z ^ (δ ^ 2) := by rw [Real.rpow_def_of_pos hz_pos, mul_comm]
          rw [Real.rpow_neg hz_pos.le]
          have h2 : (z ^ (δ ^ 2))⁻¹ ≤ (1 / η)⁻¹ := inv_anti₀ (by positivity) h1
          simpa using h2
        have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * C₁ * δ ^ 2 := by positivity
        linarith
      ·
        have hkM : M ≤ k := by omega
        have hkδ_ge1 : 1 ≤ (k : ℝ) * δ := by
          have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkM
          have hMd : (M : ℝ) * δ = 1 := by simp only [δ]; field_simp
          nlinarith
        set N_sub : ℕ := M * M
        have hNsub_pos : 0 < N_sub := by positivity
        set η₁ : ℝ := min (η / 64) (δ ^ 2 / 4)
        have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by positivity)
        obtain ⟨Z_ih, hZ_ih2, h_ih⟩ := ih (by omega) η₁ hη₁_pos
        have hlim0 := tendsto_sum_log_div_prime (sq_pos_of_pos hδ_pos) (by nlinarith : δ ^ 2 < δ)
        obtain ⟨Z_p0, hZ_p0⟩ := Metric.tendsto_atTop.mp hlim0 η₁ hη₁_pos
        set a_bin : ℝ := δ
        set b_bin : ℝ := 1 - δ ^ 2
        have hab_bin : a_bin < b_bin := by nlinarith
        set h_bin : ℝ := (b_bin - a_bin) / (N_sub : ℝ)
        have hh_bin_pos : 0 < h_bin := div_pos (sub_pos.mpr hab_bin) (by positivity)
        have hbin_lim : ∀ i ∈ Finset.range N_sub,
            ∃ Zi : ℝ, ∀ z : ℝ, Zi ≤ z →
              h_bin - η₁ / (N_sub : ℝ) ≤
                (∑ q ∈ (Finset.Ioc ⌊z ^ (a_bin + (i : ℝ) * h_bin)⌋₊
                    ⌊z ^ (a_bin + ((i + 1 : ℕ) : ℝ) * h_bin)⌋₊).filter Nat.Prime,
                  Real.log (q : ℝ) / (q : ℝ)) / Real.log z := by
          intro i _
          have ha_i : 0 < a_bin + (i : ℝ) * h_bin := by positivity
          have hab_i : a_bin + (i : ℝ) * h_bin < a_bin + ((i + 1 : ℕ) : ℝ) * h_bin := by
            push_cast; linarith
          have hlim_i := tendsto_sum_log_div_prime ha_i hab_i
          obtain ⟨Zi, hZi⟩ := Metric.tendsto_atTop.mp hlim_i (η₁ / (N_sub : ℝ)) (by positivity)
          refine ⟨Zi, fun z hz => ?_⟩
          have hd := hZi z hz
          rw [Real.dist_eq, abs_lt] at hd
          have hdiff : a_bin + ((i + 1 : ℕ) : ℝ) * h_bin - (a_bin + (i : ℝ) * h_bin) = h_bin := by
            push_cast; ring
          rw [hdiff] at hd
          linarith
        have hZ_bins : ∃ Zb : ℝ, ∀ i ∈ Finset.range N_sub, ∀ z : ℝ, Zb ≤ z →
            h_bin - η₁ / (N_sub : ℝ) ≤
              (∑ q ∈ (Finset.Ioc ⌊z ^ (a_bin + (i : ℝ) * h_bin)⌋₊
                  ⌊z ^ (a_bin + ((i + 1 : ℕ) : ℝ) * h_bin)⌋₊).filter Nat.Prime,
                Real.log (q : ℝ) / (q : ℝ)) / Real.log z := by
          choose Zf hZf using hbin_lim
          refine ⟨(Finset.range N_sub).sup' ⟨0, Finset.mem_range.mpr hNsub_pos⟩
              (fun i => if hi : i ∈ Finset.range N_sub then Zf i hi else 0),
            fun i hi z hz => hZf i hi z ?_⟩
          have hle := Finset.le_sup'
            (f := fun j => if hj : j ∈ Finset.range N_sub then Zf j hj else 0) hi
          rw [dite_eq_left hi] at hle
          exact hle.trans hz
        obtain ⟨Z_bins, hZb⟩ := hZ_bins
        refine ⟨max (max Z_ih Z_p0) (max Z_bins 2), (le_max_right _ _).trans (le_max_right _ _),
          fun z hz s hs => ?_⟩
        have hz_ih : Z_ih ≤ z := (le_max_left _ _).trans ((le_max_left _ _).trans hz)
        have hz_p0 : Z_p0 ≤ z := (le_max_right _ _).trans ((le_max_left _ _).trans hz)
        have hz_bins : Z_bins ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
        have hz2 : 2 ≤ z := (le_max_right _ _).trans ((le_max_right _ _).trans hz)
        have hz_pos : 0 < z := by linarith
        have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
        by_cases hs_old : s ≤ (k : ℝ) * δ
        · have hprev := h_ih z hz_ih s ⟨hs.1, hs_old⟩
          have hstep_nn : 0 ≤ C₁ * δ ^ 2 := by positivity
          have hη₁_le : η₁ ≤ η := (min_le_left _ _).trans (by linarith)
          push_cast; linarith
        ·
          set I := Set.Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)
          set E_k : ℝ := (k : ℝ) * C₁ * δ ^ 2 + η₁
          set S_def : Set ℝ := (fun u => smoothDens z u - cR.R u) '' I
          have hIne : I.Nonempty := ⟨(k : ℝ) * δ, le_rfl, by push_cast; linarith⟩
          have hSne : S_def.Nonempty := hIne.image _
          have hSbdd : BddBelow S_def := by
            refine ⟨-1, ?_⟩
            rintro _ ⟨u, hu, rfl⟩
            have hu0 : 0 ≤ u := (by positivity : (0 : ℝ) ≤ (k : ℝ) * δ).trans hu.1
            have hR1 : cR.R u ≤ 1 := (cR.R_anti (by norm_num) hu0 (hkδ_ge1.trans hu.1)).trans
              (cR.R_le_one 1 ⟨by norm_num, le_rfl⟩)
            linarith [smoothDens_nonneg hz_pos (s := u)]
          set D₀ : ℝ := sInf S_def
          have hD₀_le_s : D₀ ≤ smoothDens z s - cR.R s :=
            csInf_le hSbdd ⟨s, ⟨le_of_not_ge hs_old, hs.2⟩, rfl⟩
          suffices hD₀_ge : -((k + 1 : ℕ) : ℝ) * C₁ * δ ^ 2 - η ≤ D₀ by linarith
          by_contra hlt
          push Not at hlt
          obtain ⟨y, ⟨u, huI, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt hSne (by linarith : D₀ < D₀ + η₁)
          have hu1 : 1 ≤ u := hkδ_ge1.trans huI.1
          have hu9 : u ≤ 9 := by
            have hle : ((k + 1 : ℕ) : ℝ) ≤ ((9 * M : ℕ) : ℝ) := by exact_mod_cast hk
            have : ((k + 1 : ℕ) : ℝ) * δ ≤ ((9 * M : ℕ) : ℝ) * δ :=
              mul_le_mul_of_nonneg_right hle hδ_pos.le
            have h9M : ((9 * M : ℕ) : ℝ) * δ = 9 := by simp only [δ]; push_cast; field_simp
            linarith [huI.2]
          have hD₀_lt_negEk : D₀ ≤ -E_k := by
            have h1 : C₁ * δ ^ 2 ≥ 0 := by positivity
            have h2 : η₁ ≤ η := (min_le_left _ _).trans (by linarith)
            push_cast at hlt; linarith
          have hD₀_ge_m1 : -1 ≤ D₀ := le_csInf hSne fun y hy => by
            rcases hy with ⟨v, hvI, rfl⟩
            have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ (k : ℝ) * δ).trans hvI.1
            have hR1 : cR.R v ≤ 1 := (cR.R_anti (by norm_num) hv0 (hkδ_ge1.trans hvI.1)).trans
              (cR.R_le_one 1 ⟨by norm_num, le_rfl⟩)
            linarith [smoothDens_nonneg hz_pos (s := v)]
          have hmain := smoothDens_sum_le hz2 hu1
          set P₀ := (Finset.Ioc ⌊z ^ (δ ^ 2)⌋₊ ⌊z ^ δ⌋₊).filter Nat.Prime
          let Pbin : ℕ → Finset ℕ := fun i =>
            (Finset.Ioc ⌊z ^ (a_bin + (i : ℝ) * h_bin)⌋₊
              ⌊z ^ (a_bin + ((i + 1 : ℕ) : ℝ) * h_bin)⌋₊).filter Nat.Prime
          have hP_sub : P₀ ∪ (Finset.range N_sub).biUnion Pbin ⊆
              (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime := by
            intro q hq
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
              P₀, Pbin, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
            rcases hq with ⟨⟨_, hhi⟩, hp⟩ | ⟨i, hi, ⟨_, hhi⟩, hp⟩
            · refine ⟨⟨hp.one_lt.le, hhi.trans (Nat.floor_mono ?_)⟩, hp⟩
              calc z ^ δ ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
                _ = z := Real.rpow_one z
            · refine ⟨⟨hp.one_lt.le, hhi.trans (Nat.floor_mono ?_)⟩, hp⟩
              have hle1 : a_bin + ((i + 1 : ℕ) : ℝ) * h_bin ≤ 1 := by
                have hiN : ((i + 1 : ℕ) : ℝ) ≤ (N_sub : ℝ) := by exact_mod_cast hi
                have hmul : ((i + 1 : ℕ) : ℝ) * h_bin ≤ (N_sub : ℝ) * h_bin :=
                  mul_le_mul_of_nonneg_right hiN hh_bin_pos.le
                have hNh : (N_sub : ℝ) * h_bin = b_bin - a_bin := by simp only [h_bin]; field_simp
                linarith [show b_bin ≤ 1 by simp only [b_bin]; nlinarith]
              calc z ^ (a_bin + ((i + 1 : ℕ) : ℝ) * h_bin) ≤ z ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith) hle1
                _ = z := Real.rpow_one z
          have hdisj0 : Disjoint P₀ ((Finset.range N_sub).biUnion Pbin) := by
            rw [Finset.disjoint_left]
            intro q hq0 hqb
            simp only [P₀, Pbin, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
              Finset.mem_Ioc] at hq0 hqb
            rcases hqb with ⟨i, _, ⟨hlo, _⟩, _⟩
            have hle : ⌊z ^ δ⌋₊ ≤ ⌊z ^ (a_bin + (i : ℝ) * h_bin)⌋₊ :=
              Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith)
                (by simp only [a_bin]; exact le_add_of_nonneg_right (by positivity)))
            omega
          have hdisj_bins : Set.PairwiseDisjoint (Finset.range N_sub : Set ℕ) Pbin := by
            intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_left]
            intro q hqi hqj
            simp only [Pbin, Finset.mem_filter, Finset.mem_Ioc] at hqi hqj
            rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
            · have hijR : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
              have hexp : a_bin + ((i + 1 : ℕ) : ℝ) * h_bin ≤ a_bin + (j : ℝ) * h_bin :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hijR hh_bin_pos.le)
              have hle : ⌊z ^ (a_bin + ((i + 1 : ℕ) : ℝ) * h_bin)⌋₊ ≤
                  ⌊z ^ (a_bin + (j : ℝ) * h_bin)⌋₊ :=
                Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hz2]) hexp)
              omega
            · have hjiR : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlt
              have hexp : a_bin + ((j + 1 : ℕ) : ℝ) * h_bin ≤ a_bin + (i : ℝ) * h_bin :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hjiR hh_bin_pos.le)
              have hle : ⌊z ^ (a_bin + ((j + 1 : ℕ) : ℝ) * h_bin)⌋₊ ≤
                  ⌊z ^ (a_bin + (i : ℝ) * h_bin)⌋₊ :=
                Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hz2]) hexp)
              omega
          let term : ℕ → ℝ := fun q =>
            (Real.log (q : ℝ) / ((q : ℝ) * Real.log z)) *
              smoothDens z (u - Real.log (q : ℝ) / Real.log z)
          have hterm_nn : ∀ q ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, 0 ≤ term q := by
            intro q hq
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
            have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
            exact mul_nonneg (div_nonneg hlogq (by positivity)) (smoothDens_nonneg hz_pos)
          have hsum_split : ∑ q ∈ P₀, term q + ∑ i ∈ Finset.range N_sub, ∑ q ∈ Pbin i, term q ≤
              u * smoothDens z u := by
            calc ∑ q ∈ P₀, term q + ∑ i ∈ Finset.range N_sub, ∑ q ∈ Pbin i, term q
                = ∑ q ∈ P₀ ∪ (Finset.range N_sub).biUnion Pbin, term q := by
                    rw [Finset.sum_union hdisj0, Finset.sum_biUnion hdisj_bins]
              _ ≤ ∑ q ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, term q :=
                    Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun q hq _ => hterm_nn q hq
              _ ≤ u * smoothDens z u := hmain
          have hP₀_sum_bounds : (δ - δ ^ 2) - η₁ ≤
              (∑ q ∈ P₀, Real.log (q : ℝ) / (q : ℝ)) / Real.log z ∧
              (∑ q ∈ P₀, Real.log (q : ℝ) / (q : ℝ)) / Real.log z ≤ (δ - δ ^ 2) + η₁ := by
            have hd := hZ_p0 z hz_p0
            rw [Real.dist_eq, abs_lt] at hd
            exact ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
          have hP₀_lb :
              (δ - δ ^ 2) * cR.R u + (δ + η₁) * D₀ - 2 * η₁ ≤ ∑ q ∈ P₀, term q := by
            have hq_lb : ∀ q ∈ P₀, max 0 (cR.R u + D₀) ≤
                smoothDens z (u - Real.log (q : ℝ) / Real.log z) := by
              intro q hq
              refine max_le (smoothDens_nonneg hz_pos) ?_
              simp only [P₀, Finset.mem_filter, Finset.mem_Ioc] at hq
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.2.pos
              have hq_gt : z ^ (δ ^ 2) < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hq.1.1
              have hq_le : (q : ℝ) ≤ z ^ δ := (Nat.cast_le.mpr hq.1.2).trans (Nat.floor_le (by positivity))
              set t := Real.log (q : ℝ) / Real.log z
              have ht_pos : 0 < t := by
                have hlg := Real.log_lt_log (Real.rpow_pos_of_pos hz_pos _) hq_gt
                rw [Real.log_rpow hz_pos] at hlg
                rw [show t = Real.log (q : ℝ) / Real.log z from rfl, lt_div_iff₀ hlogz_pos]
                nlinarith only [hlg, hlogz_pos, sq_pos_of_pos hδ_pos]
              have ht_le_δ : t ≤ δ := by
                have hlg := Real.log_le_log hq_pos hq_le
                rw [Real.log_rpow hz_pos] at hlg
                rw [show t = Real.log (q : ℝ) / Real.log z from rfl, div_le_iff₀ hlogz_pos]
                linarith only [hlg]
              have hut_ge_d2 : δ ^ 2 ≤ u - t := by
                nlinarith only [hu1, ht_le_δ, hδ_pos, hδ_lt_quarter]
              have hR_mono : cR.R u ≤ cR.R (u - t) :=
                cR.R_anti (Set.mem_Ici.mpr (by linarith only [hut_ge_d2, sq_nonneg δ]))
                  (Set.mem_Ici.mpr (by linarith only [hu1])) (by linarith only [ht_pos])
              by_cases hut_le : u - t ≤ (k : ℝ) * δ
              · have h1 := h_ih z hz_ih (u - t) ⟨hut_ge_d2, hut_le⟩
                linarith only [h1, hR_mono, hD₀_lt_negEk]
              · have h1 : D₀ ≤ smoothDens z (u - t) - cR.R (u - t) :=
                  csInf_le hSbdd ⟨u - t, ⟨le_of_not_ge hut_le, by linarith only [huI.2, ht_pos]⟩, rfl⟩
                linarith only [h1, hR_mono]
            have hsum_ge :
                ((∑ q ∈ P₀, Real.log (q : ℝ) / (q : ℝ)) / Real.log z) * max 0 (cR.R u + D₀) ≤
                  ∑ q ∈ P₀, term q := by
              rw [Finset.sum_div, Finset.sum_mul]
              refine Finset.sum_le_sum fun q hq => ?_
              have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
              have hcoeff_nn : 0 ≤ Real.log (q : ℝ) / ((q : ℝ) * Real.log z) :=
                div_nonneg (Real.log_nonneg (by linarith only [hq2])) (by positivity)
              have heq : Real.log (q : ℝ) / (q : ℝ) / Real.log z =
                  Real.log (q : ℝ) / ((q : ℝ) * Real.log z) := by rw [div_div]
              rw [heq]
              exact mul_le_mul_of_nonneg_left (hq_lb q hq) hcoeff_nn
            have hRu_le1 : cR.R u ≤ 1 := (cR.R_anti (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith only [hu1])) hu1).trans
              (cR.R_le_one 1 ⟨by norm_num, le_rfl⟩)
            have hRu_nn : 0 ≤ cR.R u := cR.R_nonneg u
            have hD₀_nonpos : D₀ ≤ 0 := by linarith only [hD₀_lt_negEk, show 0 ≤ E_k by positivity]
            calc (δ - δ ^ 2) * cR.R u + (δ + η₁) * D₀ - 2 * η₁
                ≤ ((δ - δ ^ 2) - η₁) * max 0 (cR.R u + D₀) := by
                  by_cases hpos : 0 ≤ cR.R u + D₀
                  · rw [max_eq_right hpos]
                    nlinarith only [hD₀_nonpos, hRu_le1, hη₁_pos, sq_nonneg δ]
                  · rw [max_eq_left (le_of_not_ge hpos), mul_zero]
                    nlinarith only [hpos, hRu_nn, hD₀_nonpos, hδ_pos, hη₁_pos, sq_nonneg δ]
              _ ≤ ((∑ q ∈ P₀, Real.log (q : ℝ) / (q : ℝ)) / Real.log z) * max 0 (cR.R u + D₀) :=
                  mul_le_mul_of_nonneg_right hP₀_sum_bounds.1 (le_max_left _ _)
              _ ≤ ∑ q ∈ P₀, term q := hsum_ge
          have hbins_lb :
              (∫ t in a_bin..b_bin, cR.R (u - t)) - cR.lipConst * ((b_bin - a_bin) ^ 2 / (N_sub : ℝ)) -
                (1 - δ) * E_k - 3 * η₁ ≤
              ∑ i ∈ Finset.range N_sub, ∑ q ∈ Pbin i, term q := by
            have hu_le : u ≤ (k : ℝ) * δ + δ := by
              have h := huI.2; push_cast at h; linarith only [h]
            exact smooth_bins_lower cR hz2 hu1 hu_le hδ_pos hδ_lt_quarter hNsub_pos
              (by positivity) hη₁_pos
              (fun s hs => by
                have h1 := h_ih z hz_ih s hs
                simp only [E_k]; linarith only [h1])
              (fun i hi => hZb i hi z hz_bins)
          have hint_total :
              u * cR.R u - δ * (cR.R u + cR.lipConst * δ) - δ ^ 2 ≤
                ∫ t in a_bin..b_bin, cR.R (u - t) :=
            smooth_integral_split cR hu1 hδ_pos hδ_lt_quarter
          have hRu_le1 : cR.R u ≤ 1 :=
            (cR.R_anti (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith only [hu1])) hu1).trans
              (cR.R_le_one 1 ⟨by norm_num, le_rfl⟩)
          have hsub_le : (b_bin - a_bin) ^ 2 / (N_sub : ℝ) ≤ δ ^ 2 := by
            have hba1 : b_bin - a_bin ≤ 1 := by simp only [a_bin, b_bin]; linarith only [hδ_pos, sq_nonneg δ]
            have hba0 : 0 ≤ b_bin - a_bin := sub_nonneg.mpr hab_bin.le
            have hsq : (b_bin - a_bin) ^ 2 ≤ 1 := by nlinarith only [hba0, hba1]
            have hN_eq : (1 : ℝ) / (N_sub : ℝ) = δ ^ 2 := by
              simp only [N_sub, δ]; push_cast; field_simp
            calc (b_bin - a_bin) ^ 2 / (N_sub : ℝ)
                ≤ 1 / (N_sub : ℝ) := div_le_div_of_nonneg_right hsq (by positivity)
              _ = δ ^ 2 := hN_eq
          have hEk_le1 : E_k ≤ 1 := by
            have hk_le : (k : ℝ) ≤ ((9 * M : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 9 * M by omega)
            have hle9 : (k : ℝ) * C₁ * δ ^ 2 ≤ ((9 * M : ℕ) : ℝ) * C₁ * δ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le hC₁_pos.le) (sq_nonneg δ)
            have hη₁_le : η₁ ≤ δ ^ 2 / 4 := min_le_right _ _
            nlinarith only [hle9, h9MC₁, hε'_le1, hη₁_le, hδ_pos, hδ_lt_quarter]
          have hlt' : D₀ < -(E_k + C₁ * δ ^ 2 + (η - η₁)) := by
            simp only [E_k]; push_cast at hlt; linarith only [hlt]
          exact smooth_deficit_contradiction hu1 hu9 hδ_pos hδ_lt_quarter cR.lipConst_nonneg rfl
            (by positivity) hEk_le1 hη₁_pos (min_le_left _ _) (min_le_right _ _)
            hRu_le1 hsub_le hsum_split hP₀_lb hbins_lb hint_total hu_lt hlt'
  obtain ⟨Z, hZ2, hZ⟩ := hind (9 * M) le_rfl (ε' / 2) (by positivity)
  refine ⟨Z, hZ2, fun z hz s hs => ?_⟩
  have h9M : ((9 * M : ℕ) : ℝ) * δ = 9 := by simp only [δ]; push_cast; field_simp
  have hs_in : s ∈ Set.Icc (δ ^ 2) (((9 * M : ℕ) : ℝ) * δ) := ⟨hδ_sq_lt_s₀.le.trans hs.1, h9M.symm ▸ hs.2⟩
  have hres := hZ z hz s hs_in
  linarith

end GranvilleLumley
