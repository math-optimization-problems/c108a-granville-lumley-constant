module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.LSeries.WeakPNT

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

open Finset Filter MeasureTheory Real Topology

namespace GranvilleLumley

noncomputable def primeLogFn (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

lemma sum_primeLogFn_eq_theta (x : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, primeLogFn k = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

theorem sum_prime_log_mul_bounds {f : ℝ → ℝ} {A B ε : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B)
    (hf_nn : ∀ t ∈ Set.Icc A B, 0 ≤ f t)
    (hf_diff : ∀ t ∈ Set.Icc A B, DifferentiableAt ℝ f t)
    (hf'_nonpos : ∀ t ∈ Set.Icc A B, deriv f t ≤ 0)
    (hf'_cont : ContinuousOn (deriv f) (Set.Icc A B))
    (hf_cont : ContinuousOn f (Set.Icc A B))
    (hθ_lo : ∀ t ∈ Set.Icc A B, (1 - ε) * t ≤ Chebyshev.theta t)
    (hθ_hi : ∀ t ∈ Set.Icc A B, Chebyshev.theta t ≤ (1 + ε) * t) :
    (1 - ε) * (∫ t in A..B, f t) - 2 * ε * (A * f A) ≤
      ∑ q ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, f q * Real.log q ∧
    ∑ q ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, f q * Real.log q ≤
      (1 + ε) * (∫ t in A..B, f t) + 2 * ε * (A * f A) := by
  have hf'_int : IntegrableOn (deriv f) (Set.Icc A B) := hf'_cont.integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul primeLogFn hA hAB hf_diff hf'_int
  have hsum_eq :
      ∑ q ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, f q * Real.log q =
        ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f k * primeLogFn k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold primeLogFn
    split_ifs <;> ring
  rw [hsum_eq, habel]
  simp_rw [sum_primeLogFn_eq_theta]
  rw [← intervalIntegral.integral_of_le hAB]
  have h_ibp :
      ∫ t in A..B, deriv f t * t = B * f B - A * f A - ∫ t in A..B, f t := by
    have hderiv_tf : ∀ t ∈ Set.uIcc A B,
        HasDerivAt (fun x => x * f x) (1 * f t + t * deriv f t) t := by
      intro t ht
      rw [Set.uIcc_of_le hAB] at ht
      exact (hasDerivAt_id t).mul (hf_diff t ht).hasDerivAt
    have hcont_f : IntervalIntegrable f volume A B :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mpr hf_cont.integrableOn_Icc
    have hcont_tf' : IntervalIntegrable (fun t => t * deriv f t) volume A B :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mpr (continuousOn_id.mul hf'_cont).integrableOn_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_tf
      (by simpa [one_mul] using hcont_f.add hcont_tf')
    have hadd : ∫ t in A..B, (1 * f t + t * deriv f t) =
        (∫ t in A..B, f t) + ∫ t in A..B, t * deriv f t := by
      simpa [one_mul] using intervalIntegral.integral_add hcont_f hcont_tf'
    have hcomm : ∫ t in A..B, deriv f t * t = ∫ t in A..B, t * deriv f t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    linarith
  have hθ_int_ii : IntervalIntegrable (fun t => deriv f t * Chebyshev.theta t) volume A B := by
    have h1 := integrableOn_mul_sum_Icc (m := 0) primeLogFn hA hf'_int
    have h2 : IntegrableOn (fun t => deriv f t * Chebyshev.theta t) (Set.Icc A B) := by
      simpa only [sum_primeLogFn_eq_theta] using h1
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mpr h2
  have ht_int_ii : IntervalIntegrable (fun t => deriv f t * t) volume A B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mpr (hf'_cont.mul continuousOn_id).integrableOn_Icc
  have hint_lo :
      (1 + ε) * ∫ t in A..B, deriv f t * t ≤ ∫ t in A..B, deriv f t * Chebyshev.theta t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hAB (ht_int_ii.const_mul _) hθ_int_ii ?_
    intro t ht
    have h1 : (1 + ε) * (deriv f t * t) = deriv f t * ((1 + ε) * t) := by ring
    rw [h1]
    exact mul_le_mul_of_nonpos_left (hθ_hi t ht) (hf'_nonpos t ht)
  have hint_hi :
      ∫ t in A..B, deriv f t * Chebyshev.theta t ≤ (1 - ε) * ∫ t in A..B, deriv f t * t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hAB hθ_int_ii (ht_int_ii.const_mul _) ?_
    intro t ht
    have h1 : (1 - ε) * (deriv f t * t) = deriv f t * ((1 - ε) * t) := by ring
    rw [h1]
    exact mul_le_mul_of_nonpos_left (hθ_lo t ht) (hf'_nonpos t ht)
  have hfA_nn : 0 ≤ f A := hf_nn A (Set.left_mem_Icc.mpr hAB)
  have hfB_nn : 0 ≤ f B := hf_nn B (Set.right_mem_Icc.mpr hAB)
  have hθB_lo : (1 - ε) * B ≤ Chebyshev.theta B := hθ_lo B (Set.right_mem_Icc.mpr hAB)
  have hθB_hi : Chebyshev.theta B ≤ (1 + ε) * B := hθ_hi B (Set.right_mem_Icc.mpr hAB)
  have hθA_lo : (1 - ε) * A ≤ Chebyshev.theta A := hθ_lo A (Set.left_mem_Icc.mpr hAB)
  have hθA_hi : Chebyshev.theta A ≤ (1 + ε) * A := hθ_hi A (Set.left_mem_Icc.mpr hAB)
  have hB1 : (1 - ε) * (B * f B) ≤ f B * Chebyshev.theta B := by
    have := mul_le_mul_of_nonneg_left hθB_lo hfB_nn
    have hEq : (1 - ε) * (B * f B) = f B * ((1 - ε) * B) := by ring
    linarith
  have hB2 : f B * Chebyshev.theta B ≤ (1 + ε) * (B * f B) := by
    have := mul_le_mul_of_nonneg_left hθB_hi hfB_nn
    have hEq : (1 + ε) * (B * f B) = f B * ((1 + ε) * B) := by ring
    linarith
  have hA1 : (1 - ε) * (A * f A) ≤ f A * Chebyshev.theta A := by
    have := mul_le_mul_of_nonneg_left hθA_lo hfA_nn
    have hEq : (1 - ε) * (A * f A) = f A * ((1 - ε) * A) := by ring
    linarith
  have hA2 : f A * Chebyshev.theta A ≤ (1 + ε) * (A * f A) := by
    have := mul_le_mul_of_nonneg_left hθA_hi hfA_nn
    have hEq : (1 + ε) * (A * f A) = f A * ((1 + ε) * A) := by ring
    linarith
  have hexp_lo : (1 - ε) * (B * f B - A * f A - ∫ t in A..B, f t) =
      (1 - ε) * (B * f B) - (1 - ε) * (A * f A) - (1 - ε) * ∫ t in A..B, f t := by ring
  have hexp_hi : (1 + ε) * (B * f B - A * f A - ∫ t in A..B, f t) =
      (1 + ε) * (B * f B) - (1 + ε) * (A * f A) - (1 + ε) * ∫ t in A..B, f t := by ring
  have hdiff_A1 : (1 - ε) * (A * f A) - (1 + ε) * (A * f A) = -(2 * ε * (A * f A)) := by ring
  have hdiff_A2 : (1 + ε) * (A * f A) - (1 - ε) * (A * f A) = 2 * ε * (A * f A) := by ring
  rw [h_ibp, hexp_hi] at hint_lo
  rw [h_ibp, hexp_lo] at hint_hi
  constructor <;> linarith

lemma eventually_theta_sandwich {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      (1 - ε) * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1 + ε) * t := by
  have h := (Metric.tendsto_atTop.mp Chebyshev.tendsto_theta_div_atTop) ε hε
  obtain ⟨T₀, hT₀⟩ := h
  refine ⟨max T₀ 2, le_max_right _ _, fun t ht => ?_⟩
  have ht2 : (2 : ℝ) ≤ t := (le_max_right T₀ 2).trans ht
  have ht_pos : (0 : ℝ) < t := by linarith
  have hdist := hT₀ t ((le_max_left T₀ 2).trans ht)
  rw [Real.dist_eq, abs_lt] at hdist
  constructor
  · have h1 : 1 - ε ≤ Chebyshev.theta t / t := by linarith
    exact (le_div_iff₀ ht_pos).mp h1
  · have h2 : Chebyshev.theta t / t ≤ 1 + ε := by linarith
    exact (div_le_iff₀ ht_pos).mp h2

theorem tendsto_sum_log_div_prime {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun x : ℝ =>
      (∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log (q : ℝ) / (q : ℝ)) / Real.log x) atTop (𝓝 (b - a)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hba : 0 < b - a := sub_pos.mpr hab
  set ε : ℝ := min (δ / (2 * (b - a))) (1 / 4) with hε_def
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_ba : ε * (b - a) ≤ δ / 2 := by
    calc ε * (b - a) ≤ (δ / (2 * (b - a))) * (b - a) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hba.le
      _ = δ / 2 := by field_simp
  obtain ⟨T, hT2, hθ⟩ := eventually_theta_sandwich hε_pos
  set X₀ : ℝ := max (Real.exp (max (Real.log T / a) (4 * ε / δ + 1))) (Real.exp 2)
  refine ⟨X₀, fun x hx => ?_⟩
  have hx_e2 : Real.exp 2 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := (Real.exp_pos 2).trans_le hx_e2
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hx_e2
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_ge : max (Real.log T / a) (4 * ε / δ + 1) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hx)
    rwa [Real.log_exp] at h1
  have hT_le_xa : T ≤ x ^ a := by
    have h1 : Real.log T ≤ a * Real.log x := by
      have := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hlogx_ge)
      linarith
    have hTpos : 0 < T := by linarith
    calc T = Real.exp (Real.log T) := (Real.exp_log hTpos).symm
      _ ≤ Real.exp (a * Real.log x) := Real.exp_le_exp.mpr h1
      _ = x ^ a := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  have hxa_le_xb : x ^ a ≤ x ^ b :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (2 : ℝ)]) hab.le
  have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx_pos a
  have hderiv_inv : ∀ t ∈ Set.Icc (x ^ a) (x ^ b),
      HasDerivAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := hxa_pos.trans_le ht.1
    exact hasDerivAt_inv ht_pos.ne'
  have hderiv_eq : ∀ t ∈ Set.Icc (x ^ a) (x ^ b), deriv (fun u : ℝ => u⁻¹) t = -(t ^ 2)⁻¹ :=
    fun t ht => (hderiv_inv t ht).deriv
  have hcont_f : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc (x ^ a) (x ^ b)) :=
    continuousOn_inv₀.mono fun t ht => (hxa_pos.trans_le ht.1).ne'
  have hcont_f' : ContinuousOn (deriv (fun u : ℝ => u⁻¹)) (Set.Icc (x ^ a) (x ^ b)) := by
    have h1 : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc (x ^ a) (x ^ b)) :=
      (ContinuousOn.inv₀
        (continuousOn_pow 2 : ContinuousOn (fun t : ℝ => t ^ 2) (Set.Icc (x ^ a) (x ^ b)))
        fun t ht => pow_ne_zero 2 (hxa_pos.trans_le ht.1).ne').neg
    exact h1.congr hderiv_eq
  have hbound := sum_prime_log_mul_bounds (f := fun u : ℝ => u⁻¹)
    hxa_pos.le hxa_le_xb
    (fun t ht => inv_nonneg.mpr (hxa_pos.trans_le ht.1).le)
    (fun t ht => (hderiv_inv t ht).differentiableAt)
    (fun t ht => by rw [hderiv_eq t ht]; exact neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg t)))
    hcont_f' hcont_f
    (fun t ht => (hθ t (hT_le_xa.trans ht.1)).1)
    (fun t ht => (hθ t (hT_le_xa.trans ht.1)).2)
  have hint : ∫ t in (x ^ a)..(x ^ b), t⁻¹ = (b - a) * Real.log x := by
    rw [integral_inv_of_pos hxa_pos (hxa_pos.trans_le hxa_le_xb)]
    rw [Real.log_div (Real.rpow_pos_of_pos hx_pos b).ne' hxa_pos.ne',
        Real.log_rpow hx_pos, Real.log_rpow hx_pos]
    ring
  have hsum_rw :
      ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ * Real.log (q : ℝ) =
        ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) := by
    refine Finset.sum_congr rfl fun q _ => by rw [div_eq_inv_mul]
  rw [hsum_rw, hint, mul_inv_cancel₀ hxa_pos.ne'] at hbound
  have h2ε_div : 2 * ε / Real.log x < δ / 2 := by
    have h1 : 4 * ε / δ < Real.log x := by
      have := (le_max_right _ _).trans hlogx_ge
      linarith
    rw [div_lt_iff₀ hlogx_pos]
    have h2 : 4 * ε < δ * Real.log x := by
      have := (div_lt_iff₀ hδ).mp h1
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  have hlo : (1 - ε) * (b - a) - 2 * ε / Real.log x ≤
      (∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log (q : ℝ) / (q : ℝ)) / Real.log x := by
    rw [le_div_iff₀ hlogx_pos]
    have := hbound.1
    have hEq : ((1 - ε) * (b - a) - 2 * ε / Real.log x) * Real.log x =
        (1 - ε) * ((b - a) * Real.log x) - 2 * ε * 1 := by
      field_simp
    linarith
  have hhi : (∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log (q : ℝ) / (q : ℝ)) / Real.log x ≤
      (1 + ε) * (b - a) + 2 * ε / Real.log x := by
    rw [div_le_iff₀ hlogx_pos]
    have := hbound.2
    have hEq : ((1 + ε) * (b - a) + 2 * ε / Real.log x) * Real.log x =
        (1 + ε) * ((b - a) * Real.log x) + 2 * ε * 1 := by
      field_simp
    linarith
  constructor <;> linarith

theorem tendsto_sum_inv_prime {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun x : ℝ =>
      ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))
      atTop (𝓝 (Real.log (b / a))) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hb : 0 < b := ha.trans hab
  have hlogba_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  set ε : ℝ := min (δ / (2 * Real.log (b / a))) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_log : ε * Real.log (b / a) ≤ δ / 2 := by
    calc ε * Real.log (b / a) ≤ (δ / (2 * Real.log (b / a))) * Real.log (b / a) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hlogba_pos.le
      _ = δ / 2 := by field_simp
  obtain ⟨T, hT2, hθ⟩ := eventually_theta_sandwich hε_pos
  set T' : ℝ := max T (Real.exp 2)
  set X₀ : ℝ := max (Real.exp (max (Real.log T' / a) (4 * ε / (a * δ) + 1))) (Real.exp 2)
  refine ⟨X₀, fun x hx => ?_⟩
  have hx_e2 : Real.exp 2 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := (Real.exp_pos 2).trans_le hx_e2
  have hlogx_ge : max (Real.log T' / a) (4 * ε / (a * δ) + 1) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hx)
    rwa [Real.log_exp] at h1
  have hlogx_pos : 0 < Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos 2) hx_e2
    rw [Real.log_exp] at h1
    linarith
  have hT'_le_xa : T' ≤ x ^ a := by
    have h1 : Real.log T' ≤ a * Real.log x := by
      have := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hlogx_ge)
      linarith
    have hT'pos : 0 < T' := (Real.exp_pos 2).trans_le (le_max_right _ _)
    calc T' = Real.exp (Real.log T') := (Real.exp_log hT'pos).symm
      _ ≤ Real.exp (a * Real.log x) := Real.exp_le_exp.mpr h1
      _ = x ^ a := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  have hT_le_xa : T ≤ x ^ a := (le_max_left _ _).trans hT'_le_xa
  have he2_le_xa : Real.exp 2 ≤ x ^ a := (le_max_right _ _).trans hT'_le_xa
  have hxa_pos : 0 < x ^ a := (Real.exp_pos 2).trans_le he2_le_xa
  have hxa_le_xb : x ^ a ≤ x ^ b :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (2 : ℝ)]) hab.le
  let f : ℝ → ℝ := fun t => (t * Real.log t)⁻¹
  have hlogt_pos : ∀ t ∈ Set.Icc (x ^ a) (x ^ b), 0 < Real.log t := by
    intro t ht
    have h1 := Real.log_le_log (Real.exp_pos 2) (he2_le_xa.trans ht.1)
    rw [Real.log_exp] at h1
    linarith
  have ht_pos : ∀ t ∈ Set.Icc (x ^ a) (x ^ b), 0 < t :=
    fun t ht => hxa_pos.trans_le ht.1
  have hderiv_f : ∀ t ∈ Set.Icc (x ^ a) (x ^ b),
      HasDerivAt f (-(Real.log t + 1) / (t * Real.log t) ^ 2) t := by
    intro t ht
    have htp := ht_pos t ht
    have hlp := hlogt_pos t ht
    have hmul : HasDerivAt (fun u => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log htp.ne')
    have hmul' : HasDerivAt (fun u => u * Real.log u) (Real.log t + 1) t := by
      simpa [mul_inv_cancel₀ htp.ne'] using hmul
    exact hmul'.inv (mul_ne_zero htp.ne' hlp.ne')
  have hderiv_eq : ∀ t ∈ Set.Icc (x ^ a) (x ^ b),
      deriv f t = -(Real.log t + 1) / (t * Real.log t) ^ 2 :=
    fun t ht => (hderiv_f t ht).deriv
  have hcont_log : ContinuousOn Real.log (Set.Icc (x ^ a) (x ^ b)) :=
    Real.continuousOn_log.mono fun t ht => (ht_pos t ht).ne'
  have hcont_f : ContinuousOn f (Set.Icc (x ^ a) (x ^ b)) :=
    (continuousOn_id.mul hcont_log).inv₀ fun t ht => mul_ne_zero (ht_pos t ht).ne' (hlogt_pos t ht).ne'
  have hcont_f' : ContinuousOn (deriv f) (Set.Icc (x ^ a) (x ^ b)) := by
    have h1 : ContinuousOn (fun t => -(Real.log t + 1) / (t * Real.log t) ^ 2)
        (Set.Icc (x ^ a) (x ^ b)) :=
      (hcont_log.add continuousOn_const).neg.div
        ((continuousOn_id.mul hcont_log).pow 2)
        fun t ht => pow_ne_zero 2 (mul_ne_zero (ht_pos t ht).ne' (hlogt_pos t ht).ne')
    exact h1.congr hderiv_eq
  have hbound := sum_prime_log_mul_bounds (f := f)
    hxa_pos.le hxa_le_xb
    (fun t ht => inv_nonneg.mpr (mul_nonneg (ht_pos t ht).le (hlogt_pos t ht).le))
    (fun t ht => (hderiv_f t ht).differentiableAt)
    (fun t ht => by
      rw [hderiv_eq t ht]
      have hlp := hlogt_pos t ht
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    hcont_f' hcont_f
    (fun t ht => (hθ t (hT_le_xa.trans ht.1)).1)
    (fun t ht => (hθ t (hT_le_xa.trans ht.1)).2)
  have hint : ∫ t in (x ^ a)..(x ^ b), f t = Real.log (b / a) := by
    have hftc_deriv : ∀ t ∈ Set.uIcc (x ^ a) (x ^ b),
        HasDerivAt (fun u => Real.log (Real.log u)) (f t) t := by
      intro t ht
      rw [Set.uIcc_of_le hxa_le_xb] at ht
      have htp := ht_pos t ht
      have hlp := hlogt_pos t ht
      have h1 : HasDerivAt (fun u => Real.log (Real.log u)) ((Real.log t)⁻¹ * t⁻¹) t :=
        (Real.hasDerivAt_log hlp.ne').comp t (Real.hasDerivAt_log htp.ne')
      convert h1 using 1
      change (t * Real.log t)⁻¹ = (Real.log t)⁻¹ * t⁻¹
      rw [mul_inv_rev]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_deriv
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hxa_le_xb).mpr hcont_f.integrableOn_Icc)]
    rw [Real.log_rpow hx_pos, Real.log_rpow hx_pos,
        ← Real.log_div (mul_pos hb hlogx_pos).ne' (mul_pos ha hlogx_pos).ne']
    congr 1
    field_simp
  have hsum_rw :
      ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, f q * Real.log (q : ℝ) =
        ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.2.two_le
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hlogq_ne : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    simp only [f]
    field_simp
  rw [hsum_rw, hint] at hbound
  have hAfA : x ^ a * f (x ^ a) = 1 / (a * Real.log x) := by
    simp only [f]
    rw [Real.log_rpow hx_pos]
    have hne1 : (x ^ a) ≠ 0 := hxa_pos.ne'
    have hne2 : a * Real.log x ≠ 0 := (mul_pos ha hlogx_pos).ne'
    field_simp
  rw [hAfA] at hbound
  have h2ε_small : 2 * ε * (1 / (a * Real.log x)) < δ / 2 := by
    have h1 : 4 * ε / (a * δ) < Real.log x := by
      have := (le_max_right _ _).trans hlogx_ge
      linarith
    have had : 0 < a * δ := mul_pos ha hδ
    have h2 : 4 * ε < (a * δ) * Real.log x := by
      have := (div_lt_iff₀ had).mp h1
      linarith
    have h3 : 0 < a * Real.log x := mul_pos ha hlogx_pos
    rw [mul_one_div, div_lt_iff₀ h3]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem tendsto_sum_inv_prime_mul_log {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun x : ℝ =>
      Real.log x * ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        (1 : ℝ) / ((q : ℝ) * Real.log (q : ℝ)))
      atTop (𝓝 (1 / a - 1 / b)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hb : 0 < b := ha.trans hab
  have hdiff_pos : 0 < 1 / a - 1 / b := by
    rw [sub_pos, one_div_lt_one_div hb ha]
    exact hab
  set ε : ℝ := min (δ / (2 * (1 / a - 1 / b))) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_diff : ε * (1 / a - 1 / b) ≤ δ / 2 := by
    calc ε * (1 / a - 1 / b) ≤ (δ / (2 * (1 / a - 1 / b))) * (1 / a - 1 / b) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hdiff_pos.le
      _ = δ / 2 := by field_simp
  obtain ⟨T, hT2, hθ⟩ := eventually_theta_sandwich hε_pos
  set T' : ℝ := max T (Real.exp 2)
  set X₀ : ℝ := max (Real.exp (max (Real.log T' / a) (4 * ε / (a ^ 2 * δ) + 1))) (Real.exp 2)
  refine ⟨X₀, fun x hx => ?_⟩
  have hx_e2 : Real.exp 2 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := (Real.exp_pos 2).trans_le hx_e2
  have hlogx_ge : max (Real.log T' / a) (4 * ε / (a ^ 2 * δ) + 1) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hx)
    rwa [Real.log_exp] at h1
  have hlogx_pos : 0 < Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos 2) hx_e2
    rw [Real.log_exp] at h1
    linarith
  have hT'_le_xa : T' ≤ x ^ a := by
    have h1 : Real.log T' ≤ a * Real.log x := by
      have := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hlogx_ge)
      linarith
    have hT'pos : 0 < T' := (Real.exp_pos 2).trans_le (le_max_right _ _)
    calc T' = Real.exp (Real.log T') := (Real.exp_log hT'pos).symm
      _ ≤ Real.exp (a * Real.log x) := Real.exp_le_exp.mpr h1
      _ = x ^ a := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  have hT_le_xa : T ≤ x ^ a := (le_max_left _ _).trans hT'_le_xa
  have he2_le_xa : Real.exp 2 ≤ x ^ a := (le_max_right _ _).trans hT'_le_xa
  have hxa_pos : 0 < x ^ a := (Real.exp_pos 2).trans_le he2_le_xa
  have hxa_le_xb : x ^ a ≤ x ^ b :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (2 : ℝ)]) hab.le
  let f : ℝ → ℝ := fun t => (t * (Real.log t) ^ 2)⁻¹
  have hlogt_pos : ∀ t ∈ Set.Icc (x ^ a) (x ^ b), 0 < Real.log t := by
    intro t ht
    have h1 := Real.log_le_log (Real.exp_pos 2) (he2_le_xa.trans ht.1)
    rw [Real.log_exp] at h1
    linarith
  have ht_pos : ∀ t ∈ Set.Icc (x ^ a) (x ^ b), 0 < t :=
    fun t ht => hxa_pos.trans_le ht.1
  have hderiv_f : ∀ t ∈ Set.Icc (x ^ a) (x ^ b),
      HasDerivAt f (-((Real.log t) ^ 2 + 2 * Real.log t) / (t * (Real.log t) ^ 2) ^ 2) t := by
    intro t ht
    have htp := ht_pos t ht
    have hlp := hlogt_pos t ht
    have hlog2 : HasDerivAt (fun u => (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t := by
      have h1 := HasDerivAt.fun_pow (Real.hasDerivAt_log htp.ne') 2
      convert h1 using 1
      ring
    have hmul : HasDerivAt (fun u => u * (Real.log u) ^ 2)
        (1 * (Real.log t) ^ 2 + t * (2 * Real.log t * t⁻¹)) t :=
      (hasDerivAt_id t).mul hlog2
    have hmul' : HasDerivAt (fun u => u * (Real.log u) ^ 2)
        ((Real.log t) ^ 2 + 2 * Real.log t) t := by
      convert hmul using 1
      field_simp
    have hinv := hmul'.inv (mul_ne_zero htp.ne' (pow_ne_zero 2 hlp.ne'))
    convert hinv using 1
  have hderiv_eq : ∀ t ∈ Set.Icc (x ^ a) (x ^ b),
      deriv f t = -((Real.log t) ^ 2 + 2 * Real.log t) / (t * (Real.log t) ^ 2) ^ 2 :=
    fun t ht => (hderiv_f t ht).deriv
  have hcont_log : ContinuousOn Real.log (Set.Icc (x ^ a) (x ^ b)) :=
    Real.continuousOn_log.mono fun t ht => (ht_pos t ht).ne'
  have hcont_f : ContinuousOn f (Set.Icc (x ^ a) (x ^ b)) :=
    (continuousOn_id.mul (hcont_log.pow 2)).inv₀ fun t ht =>
      mul_ne_zero (ht_pos t ht).ne' (pow_ne_zero 2 (hlogt_pos t ht).ne')
  have hcont_f' : ContinuousOn (deriv f) (Set.Icc (x ^ a) (x ^ b)) := by
    have h1 : ContinuousOn (fun t => -((Real.log t) ^ 2 + 2 * Real.log t) /
        (t * (Real.log t) ^ 2) ^ 2) (Set.Icc (x ^ a) (x ^ b)) :=
      ((hcont_log.pow 2).add (continuousOn_const.mul hcont_log)).neg.div
        ((continuousOn_id.mul (hcont_log.pow 2)).pow 2)
        fun t ht => pow_ne_zero 2 (mul_ne_zero (ht_pos t ht).ne' (pow_ne_zero 2 (hlogt_pos t ht).ne'))
    exact h1.congr hderiv_eq
  have hbound := sum_prime_log_mul_bounds (f := f)
    hxa_pos.le hxa_le_xb
    (fun t ht => inv_nonneg.mpr (mul_nonneg (ht_pos t ht).le (sq_nonneg _)))
    (fun t ht => (hderiv_f t ht).differentiableAt)
    (fun t ht => by
      rw [hderiv_eq t ht]
      have hlp := hlogt_pos t ht
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _))
    hcont_f' hcont_f
    (fun t ht => (hθ t (hT_le_xa.trans ht.1)).1)
    (fun t ht => (hθ t (hT_le_xa.trans ht.1)).2)
  have hint : ∫ t in (x ^ a)..(x ^ b), f t = (1 / a - 1 / b) / Real.log x := by
    have hftc_deriv : ∀ t ∈ Set.uIcc (x ^ a) (x ^ b),
        HasDerivAt (fun u => -(Real.log u)⁻¹) (f t) t := by
      intro t ht
      rw [Set.uIcc_of_le hxa_le_xb] at ht
      have htp := ht_pos t ht
      have hlp := hlogt_pos t ht
      have h1 := ((Real.hasDerivAt_log htp.ne').inv hlp.ne').neg
      convert h1 using 1
      change (t * Real.log t ^ 2)⁻¹ = -(-t⁻¹ / Real.log t ^ 2)
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_deriv
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hxa_le_xb).mpr hcont_f.integrableOn_Icc)]
    rw [Real.log_rpow hx_pos, Real.log_rpow hx_pos]
    field_simp
    ring
  have hsum_rw :
      ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, f q * Real.log (q : ℝ) =
        ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
          (1 : ℝ) / ((q : ℝ) * Real.log (q : ℝ)) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.2.two_le
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hlogq_ne : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    simp only [f]
    field_simp
  rw [hsum_rw, hint] at hbound
  have hAfA : x ^ a * f (x ^ a) = 1 / (a ^ 2 * (Real.log x) ^ 2) := by
    simp only [f]
    rw [Real.log_rpow hx_pos]
    have hne1 : (x ^ a) ≠ 0 := hxa_pos.ne'
    have hne2 : a * Real.log x ≠ 0 := (mul_pos ha hlogx_pos).ne'
    field_simp
  rw [hAfA] at hbound
  have h2ε_small : 2 * ε / (a ^ 2 * Real.log x) < δ / 2 := by
    have h1 : 4 * ε / (a ^ 2 * δ) < Real.log x := by
      have := (le_max_right _ _).trans hlogx_ge
      linarith
    have ha2d : 0 < a ^ 2 * δ := by positivity
    have h2 : 4 * ε < (a ^ 2 * δ) * Real.log x := by
      have := (div_lt_iff₀ ha2d).mp h1
      linarith
    have h3 : 0 < a ^ 2 * Real.log x := by positivity
    rw [div_lt_iff₀ h3]
    linarith
  have hlo : (1 - ε) * (1 / a - 1 / b) - 2 * ε / (a ^ 2 * Real.log x) ≤
      Real.log x * ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        (1 : ℝ) / ((q : ℝ) * Real.log (q : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hbound.1 hlogx_pos.le
    have hEq : Real.log x * ((1 - ε) * ((1 / a - 1 / b) / Real.log x) -
        2 * ε * (1 / (a ^ 2 * (Real.log x) ^ 2))) =
        (1 - ε) * (1 / a - 1 / b) - 2 * ε / (a ^ 2 * Real.log x) := by
      field_simp
    linarith
  have hhi : Real.log x * ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        (1 : ℝ) / ((q : ℝ) * Real.log (q : ℝ)) ≤
      (1 + ε) * (1 / a - 1 / b) + 2 * ε / (a ^ 2 * Real.log x) := by
    have h1 := mul_le_mul_of_nonneg_left hbound.2 hlogx_pos.le
    have hEq : Real.log x * ((1 + ε) * ((1 / a - 1 / b) / Real.log x) +
        2 * ε * (1 / (a ^ 2 * (Real.log x) ^ 2))) =
        (1 + ε) * (1 / a - 1 / b) + 2 * ε / (a ^ 2 * Real.log x) := by
      field_simp
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma sum_inv_mul_sub_one_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (M : ℝ) := by
  by_cases hMN : M ≤ N
  · have htel : ∀ m : ℕ, M ≤ m →
        ∑ k ∈ Finset.Ioc M m, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
          1 / (M : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ihr =>
        by_cases hMr : M ≤ r
        · have hs : Finset.Ioc M (r + 1) = insert (r + 1) (Finset.Ioc M r) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp), ihr hMr]
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
          have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
          push_cast
          have hsub : (r : ℝ) + 1 - 1 = (r : ℝ) := by ring
          rw [hsub]
          field_simp
          ring
        · have hEq : M = r + 1 := by omega
          subst hEq
          simp
    rw [htel N hMN]
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have hEmpty : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hEmpty, Finset.sum_empty]
    positivity

theorem tendsto_prod_one_sub_inv_prime {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun x : ℝ =>
      ∏ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)))
      atTop (𝓝 (a / b)) := by
  have hb : 0 < b := ha.trans hab
  have hexp : Real.exp (-Real.log (b / a)) = a / b := by
    rw [Real.exp_neg, Real.exp_log (div_pos hb ha), inv_div]
  rw [← hexp]
  have hsum_log :
      Tendsto (fun x : ℝ =>
        ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
          Real.log (1 - (1 : ℝ) / (q : ℝ))) atTop (𝓝 (-Real.log (b / a))) := by
    have hmain := (tendsto_sum_inv_prime ha hab).neg
    have htail : Tendsto (fun x : ℝ => (1 : ℝ) / (⌊x ^ a⌋₊ : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (⌊x ^ a⌋₊ : ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun x => (Nat.sub_one_lt_floor (x ^ a)).le)
          (tendsto_atTop_add_const_right _ (-1 : ℝ) (tendsto_rpow_atTop ha))
      exact tendsto_const_nhds.div_atTop h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hmain.sub htail) hmain ?_ ?_
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.log 4 / a))] with x hx
      have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
      have hxa4 : (4 : ℝ) ≤ x ^ a := by
        have h1 := Real.log_le_log (Real.exp_pos _) hx
        rw [Real.log_exp] at h1
        have h2 : Real.log 4 ≤ a * Real.log x := by
          have := (div_le_iff₀ ha).mp h1; linarith
        calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (a * Real.log x) := Real.exp_le_exp.mpr h2
          _ = x ^ a := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      have hM : 1 ≤ ⌊x ^ a⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hterm : ∀ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
          -((1 : ℝ) / (q : ℝ)) - (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
            Real.log (1 - (1 : ℝ) / (q : ℝ)) := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.2.two_le
        have hpos : (0 : ℝ) < 1 - (1 : ℝ) / (q : ℝ) := by
          rw [sub_pos, div_lt_one (by linarith)]; linarith
        have h1 := Real.one_sub_inv_le_log_of_pos hpos
        have hEq : 1 - (1 - (1 : ℝ) / (q : ℝ))⁻¹ =
            -((1 : ℝ) / (q : ℝ)) - (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
          have hq0 : (q : ℝ) ≠ 0 := by linarith
          have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
          field_simp
          ring
        linarith
      calc -(∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) -
              (1 : ℝ) / (⌊x ^ a⌋₊ : ℝ)
          ≤ -(∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) -
              ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
                (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
            have hle1 : ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
                (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
                ∑ k ∈ Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ => ?_
              simp only [Finset.mem_Ioc] at hk
              have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
              have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
              have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
              positivity
            linarith [hle1.trans (sum_inv_mul_sub_one_le ⌊x ^ a⌋₊ ⌊x ^ b⌋₊ hM)]
        _ = ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
              (-((1 : ℝ) / (q : ℝ)) - (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
            rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        _ ≤ ∑ q ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
              Real.log (1 - (1 : ℝ) / (q : ℝ)) := Finset.sum_le_sum hterm
    · exact Filter.Eventually.of_forall fun x => by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.2.two_le
        have hpos : (0 : ℝ) < 1 - (1 : ℝ) / (q : ℝ) := by
          rw [sub_pos, div_lt_one (by linarith)]; linarith
        linarith [Real.log_le_sub_one_of_pos hpos]
  refine (Real.continuous_exp.continuousAt.tendsto.comp hsum_log).congr' ?_
  exact Filter.Eventually.of_forall fun x => by
    simp only [Function.comp_apply, Real.exp_sum]
    refine Finset.prod_congr rfl fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.2.two_le
    have hpos : (0 : ℝ) < 1 - (1 : ℝ) / (q : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    exact Real.exp_log hpos

end GranvilleLumley
