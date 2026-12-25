module

public import GranvilleLumley.SmoothRoughAsymp

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

open Finset Filter MeasureTheory Real Topology
open scoped Classical

namespace GranvilleLumley

private lemma ii_of_icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : IntegrableOn f (Set.Icc a b) volume) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr h

private lemma cont_ii {f : ℝ → ℝ} {A B a b : ℝ} (h : ContinuousOn f (Set.Icc A B))
    (ha : A ≤ a) (hb : b ≤ B) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (h.mono (Set.Icc_subset_Icc ha hb)).integrableOn_Icc

noncomputable def roughDens (z v : ℝ) : ℝ :=
  (phiRough (z ^ v) z : ℝ) / (z ^ v / Real.log z)

lemma roughDens_nonneg {z v : ℝ} (hz : 2 ≤ z) : 0 ≤ roughDens z v := by
  unfold roughDens
  have h1 : 0 < z ^ v := Real.rpow_pos_of_pos (by linarith) v
  have h2 : 0 < Real.log z := Real.log_pos (by linarith)
  positivity

lemma prime_count_band_lower {δ₀ η : ℝ} (hδ₀ : 0 < δ₀) (hη : 0 < η) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z → ∀ v ∈ Set.Icc (1 + δ₀) 5,
      1 / v - η ≤
        (((Finset.Ioc ⌊z⌋₊ ⌊z ^ v⌋₊).filter Nat.Prime).card : ℝ) / (z ^ v / Real.log z) := by
  have hpnt := Nat.isEquivalent_primeCounting
  have hdiv : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
    have hev : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      exact div_ne_zero (by linarith) (Real.log_pos (by linarith)).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hev).mp hpnt
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hdiv (η / 2) (by positivity)
  have hlog_div : Tendsto (fun z : ℝ => Real.log z / z ^ δ₀) atTop (𝓝 0) := by
    simpa using isLittleO_log_rpow_atTop hδ₀ |>.tendsto_div_nhds_zero
  obtain ⟨Z₂, hZ₂⟩ := Metric.tendsto_atTop.mp hlog_div (η / 2) (by positivity)
  set X_req : ℝ := max (max X₁ 4) 2
  set Z₁ : ℝ := Real.exp (Real.log X_req / (1 + δ₀))
  refine ⟨max (max Z₁ Z₂) 4, (by norm_num : (2 : ℝ) ≤ 4).trans (le_max_right _ _),
    fun z hz v hv => ?_⟩
  have hz4 : 4 ≤ z := (le_max_right _ _).trans hz
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hv_pos : 0 < v := by linarith [hv.1]
  have hzv_ge_Xreq : X_req ≤ z ^ v := by
    have hz1 : Z₁ ≤ z := (le_max_left _ _).trans ((le_max_left _ _).trans hz)
    have hlog := Real.log_le_log (Real.exp_pos _) hz1
    rw [Real.log_exp, div_le_iff₀ (by linarith : 0 < 1 + δ₀)] at hlog
    have hXpos : 0 < X_req := by positivity
    calc X_req = Real.exp (Real.log X_req) := (Real.exp_log hXpos).symm
      _ ≤ Real.exp ((1 + δ₀) * Real.log z) := Real.exp_le_exp.mpr (by linarith)
      _ = z ^ (1 + δ₀) := by rw [Real.rpow_def_of_pos hz_pos, mul_comm]
      _ ≤ z ^ v := Real.rpow_le_rpow_of_exponent_le (by linarith) hv.1
  have hzv_ge_X₁ : X₁ ≤ z ^ v := ((le_max_left _ _).trans (le_max_left _ _)).trans hzv_ge_Xreq
  have hzv_pos : 0 < z ^ v := Real.rpow_pos_of_pos hz_pos v
  have hlogzv_pos : 0 < Real.log (z ^ v) := by
    rw [Real.log_rpow hz_pos]; positivity
  have hfl_le : ⌊z⌋₊ ≤ ⌊z ^ v⌋₊ :=
    Nat.floor_mono (by
      calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
        _ ≤ z ^ v := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hv.1]))
  have hcard_eq :
      ((Finset.Ioc ⌊z⌋₊ ⌊z ^ v⌋₊).filter Nat.Prime).card + Nat.primeCounting ⌊z⌋₊ =
        Nat.primeCounting ⌊z ^ v⌋₊ := by
    have hpi : ∀ N : ℕ, Nat.primeCounting N = ((Finset.range (N + 1)).filter Nat.Prime).card := fun N => by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rw [hpi, hpi]
    have hdisj : Disjoint ((Finset.Ioc ⌊z⌋₊ ⌊z ^ v⌋₊).filter Nat.Prime)
        ((Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at h1 h2
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro (⟨⟨_, h2⟩, hp⟩ | ⟨h1, hp⟩) <;> exact ⟨by omega, hp⟩
    · rintro ⟨h, hp⟩
      by_cases hq : q ≤ ⌊z⌋₊
      · exact Or.inr ⟨by omega, hp⟩
      · exact Or.inl ⟨⟨by omega, by omega⟩, hp⟩
  have hpi_z_le : (Nat.primeCounting ⌊z⌋₊ : ℝ) ≤ z := by
    have h1 : Nat.primeCounting ⌊z⌋₊ ≤ ⌊z⌋₊ := by
      rw [Nat.primeCounting, Nat.primeCounting']
      have hsub : ((Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime) ⊆ Finset.Icc 1 ⌊z⌋₊ := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hq ⊢
        exact ⟨hq.2.one_lt.le, by omega⟩
      rw [Nat.count_eq_card_filter_range]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hz_pos.le)
  have hpi_zv_lo : (1 - η / 2) * (z ^ v / (v * Real.log z)) ≤ (Nat.primeCounting ⌊z ^ v⌋₊ : ℝ) := by
    have hd := hX₁ (z ^ v) hzv_ge_X₁
    rw [Real.dist_eq, abs_lt] at hd
    have h1 : 1 - η / 2 ≤ (Nat.primeCounting ⌊z ^ v⌋₊ : ℝ) / (z ^ v / Real.log (z ^ v)) := by
      linarith
    rw [le_div_iff₀ (div_pos hzv_pos hlogzv_pos), Real.log_rpow hz_pos] at h1
    linarith
  have htail_le : z / (z ^ v / Real.log z) ≤ η / 2 := by
    have hZ2_le : Z₂ ≤ z := (le_max_right _ _).trans ((le_max_left _ _).trans hz)
    have hd := hZ₂ z hZ2_le
    rw [Real.dist_eq, sub_zero, abs_lt] at hd
    have h1 : Real.log z / z ^ δ₀ ≤ η / 2 := hd.2.le
    have h2 : z ^ (1 + δ₀) ≤ z ^ v := Real.rpow_le_rpow_of_exponent_le (by linarith) hv.1
    have h3 : z * z ^ δ₀ = z ^ (1 + δ₀) := by
      rw [Real.rpow_add hz_pos, Real.rpow_one]
    have h4 : z / (z ^ v / Real.log z) ≤ Real.log z / z ^ δ₀ := by
      rw [div_div_eq_mul_div, div_le_div_iff₀ hzv_pos (Real.rpow_pos_of_pos hz_pos δ₀)]
      nlinarith
    exact h4.trans h1
  have hcardR : (((Finset.Ioc ⌊z⌋₊ ⌊z ^ v⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊z ^ v⌋₊ : ℝ) - (Nat.primeCounting ⌊z⌋₊ : ℝ) := by
    have : (((Finset.Ioc ⌊z⌋₊ ⌊z ^ v⌋₊).filter Nat.Prime).card : ℝ) + (Nat.primeCounting ⌊z⌋₊ : ℝ) =
        (Nat.primeCounting ⌊z ^ v⌋₊ : ℝ) := by exact_mod_cast hcard_eq
    linarith
  rw [hcardR, sub_div]
  have hmain_div : (1 - η / 2) / v ≤ (Nat.primeCounting ⌊z ^ v⌋₊ : ℝ) / (z ^ v / Real.log z) := by
    rw [le_div_iff₀ (div_pos hzv_pos hlogz_pos)]
    have hEq : (1 - η / 2) / v * (z ^ v / Real.log z) = (1 - η / 2) * (z ^ v / (v * Real.log z)) := by
      field_simp
    linarith
  have hsub_div : (Nat.primeCounting ⌊z⌋₊ : ℝ) / (z ^ v / Real.log z) ≤ η / 2 :=
    (div_le_div_of_nonneg_right hpi_z_le (div_pos hzv_pos hlogz_pos).le).trans htail_le
  have hv1 : 1 ≤ v := by linarith [hv.1]
  have hηv : η / 2 / v ≤ η / 2 := div_le_self (by positivity) hv1
  have hsplit : (1 - η / 2) / v = 1 / v - η / 2 / v := sub_div 1 (η / 2) v
  linarith

private lemma rough_ind_ell_lb (cW : RoughCert)
    {z v tj0 tj1 t_lo δ₁ ρ_small γ η₁ h_t Z_ih : ℝ} {k' : ℕ}
    (hk'2 : 2 ≤ k') (hk'4 : k' ≤ 4) (hZ_ih2 : 2 ≤ Z_ih)
    (hz4 : 4 ≤ z) (hv2 : 2 ≤ v) (hv5 : v ≤ 5) (hv_k : v ≤ ((k' + 1 : ℕ) : ℝ))
    (hδ₁_pos : 0 < δ₁) (hδ₁16 : δ₁ ≤ 1 / 16)
    (hρ_pos : 0 < ρ_small) (hρ_δ : ρ_small ≤ δ₁ / 40) (hρ_γ : ρ_small ≤ γ / 40)
    (htlo_def : t_lo = 1 + δ₁ / 2) (htlo_le : t_lo ≤ tj0) (htj_step : tj1 - tj0 ≤ h_t)
    (htj1_le : tj1 ≤ v / (2 + δ₁)) (h5ht_lt : 5 * h_t < γ / 2)
    (hz_log1 : Z_ih + 2 ≤ z) (hz_log2 : Real.exp (2 / ρ_small) + 2 ≤ z)
    (hγ : ∀ x ∈ Set.Icc (1 : ℝ) 5, ∀ y ∈ Set.Icc (1 : ℝ) 5, dist x y < γ → dist (cW.W x) (cW.W y) < η₁)
    (h_ih : ∀ z' : ℝ, Z_ih ≤ z' → ∀ w ∈ Set.Icc (1 + δ₁ / 2) (k' : ℝ), cW.W w - η₁ ≤ roughDens z' w)
    {ℓ : ℕ} (hℓ_lo : ⌊z ^ tj0⌋₊ < ℓ) (hℓ_hi : ℓ ≤ ⌊z ^ tj1⌋₊) :
    max 0 (cW.W (v / tj1 - 1) - 2 * η₁) *
      ((z ^ v / Real.log z) * (Real.log z / ((ℓ : ℝ) * Real.log (ℓ : ℝ)))) ≤
    (phiRough (z ^ v / (ℓ : ℝ)) ((ℓ : ℝ) - 1) : ℝ) := by
  have hz_pos : 0 < z := by linarith only [hz4]
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith only [hz4])
  have htlo_ge1 : 1 < t_lo := by linarith only [htlo_def, hδ₁_pos]
  have htj0_gt1 : 1 < tj0 := lt_of_lt_of_le htlo_ge1 htlo_le
  have hℓ_gt : z ^ tj0 < (ℓ : ℝ) := (Nat.floor_lt (by positivity)).mp hℓ_lo
  have hℓ_le : (ℓ : ℝ) ≤ z ^ tj1 := (Nat.cast_le.mpr hℓ_hi).trans (Nat.floor_le (by positivity))
  have hℓ_ge_z : z < (ℓ : ℝ) := by
    have hz_le : z ≤ z ^ tj0 := by
      calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
        _ ≤ z ^ tj0 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hz4]) htj0_gt1.le
    exact hz_le.trans_lt hℓ_gt
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith only [hz4, hℓ_ge_z]
  have hℓm1_ge : Z_ih ≤ (ℓ : ℝ) - 1 := by linarith only [hz_log1, hℓ_ge_z]
  have hℓm1_ge2 : 2 ≤ (ℓ : ℝ) - 1 := hZ_ih2.trans hℓm1_ge
  have hlog_ℓm1_pos : 0 < Real.log ((ℓ : ℝ) - 1) := Real.log_pos (by linarith only [hℓm1_ge2])
  have hlog_ℓ_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos (by linarith only [hz4, hℓ_ge_z])
  set w_ℓ : ℝ := Real.log (z ^ v / (ℓ : ℝ)) / Real.log ((ℓ : ℝ) - 1)
  have hpow_w : ((ℓ : ℝ) - 1) ^ w_ℓ = z ^ v / (ℓ : ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith only [hℓm1_ge2])]
    have h1 : Real.log ((ℓ : ℝ) - 1) * w_ℓ = Real.log (z ^ v / (ℓ : ℝ)) := by
      simp only [w_ℓ]; field_simp
    rw [h1, Real.exp_log (div_pos (Real.rpow_pos_of_pos hz_pos v) hℓ_pos)]
  set t := Real.log (ℓ : ℝ) / Real.log z
  have ht_lo : tj0 < t := by
    have hlg := Real.log_lt_log (Real.rpow_pos_of_pos hz_pos tj0) hℓ_gt
    rw [Real.log_rpow hz_pos] at hlg
    rw [show t = Real.log (ℓ : ℝ) / Real.log z from rfl, lt_div_iff₀ hlogz_pos]; linarith only [hlg]
  have ht_hi : t ≤ tj1 := by
    have hlg := Real.log_le_log hℓ_pos hℓ_le
    rw [Real.log_rpow hz_pos] at hlg
    rw [show t = Real.log (ℓ : ℝ) / Real.log z from rfl, div_le_iff₀ hlogz_pos]; linarith only [hlg]
  have ht_ge1 : 1 < t := htj0_gt1.trans ht_lo
  have htj1_gt1 : 1 < tj1 := ht_ge1.trans_le ht_hi
  have hlog_ratio_ge1 : 1 ≤ Real.log (ℓ : ℝ) / Real.log ((ℓ : ℝ) - 1) := by
    rw [one_le_div hlog_ℓm1_pos]
    exact Real.log_le_log (by linarith only [hℓm1_ge2]) (by linarith)
  have hlog_ratio_le : Real.log (ℓ : ℝ) / Real.log ((ℓ : ℝ) - 1) ≤ 1 + ρ_small := by
    have h1 : Real.log (ℓ : ℝ) - Real.log ((ℓ : ℝ) - 1) ≤ 1 / ((ℓ : ℝ) - 1) := by
      rw [← Real.log_div hℓ_pos.ne' (by linarith only [hℓm1_ge2] : (ℓ : ℝ) - 1 ≠ 0)]
      have hdiv_eq : (ℓ : ℝ) / ((ℓ : ℝ) - 1) = 1 + 1 / ((ℓ : ℝ) - 1) := by
        have hne : (ℓ : ℝ) - 1 ≠ 0 := by linarith only [hℓm1_ge2]
        field_simp; ring
      rw [hdiv_eq]
      have hpos_arg : (0 : ℝ) < 1 + 1 / ((ℓ : ℝ) - 1) := by
        have : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith only [hℓm1_ge2]
        positivity
      linarith only [Real.log_le_sub_one_of_pos hpos_arg]
    have h2 : Real.exp (2 / ρ_small) ≤ (ℓ : ℝ) - 1 := by linarith only [hz_log2, hℓ_ge_z]
    have h3 : 2 / ρ_small ≤ Real.log ((ℓ : ℝ) - 1) := by
      have hlg := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at hlg
    have h4 : 1 / ((ℓ : ℝ) - 1) ≤ ρ_small * Real.log ((ℓ : ℝ) - 1) := by
      have h6 : 2 ≤ ρ_small * Real.log ((ℓ : ℝ) - 1) := by
        have h' := (div_le_iff₀ hρ_pos).mp h3
        linarith only [h']
      have h5 : 1 ≤ ((ℓ : ℝ) - 1) * (ρ_small * Real.log ((ℓ : ℝ) - 1)) := by
        nlinarith only [hℓm1_ge2, h6]
      rw [div_le_iff₀ (by linarith only [hℓm1_ge2] : (0 : ℝ) < (ℓ : ℝ) - 1)]
      linarith only [h5]
    rw [div_le_iff₀ hlog_ℓm1_pos]
    linarith only [h1, h4]
  have hw_eq : w_ℓ = (v / t - 1) * (Real.log (ℓ : ℝ) / Real.log ((ℓ : ℝ) - 1)) := by
    simp only [w_ℓ, t]
    rw [Real.log_div (Real.rpow_pos_of_pos hz_pos v).ne' hℓ_pos.ne', Real.log_rpow hz_pos]
    have hne1 : Real.log (ℓ : ℝ) ≠ 0 := hlog_ℓ_pos.ne'
    have hne2 : Real.log z ≠ 0 := hlogz_pos.ne'
    have hne3 : Real.log ((ℓ : ℝ) - 1) ≠ 0 := hlog_ℓm1_pos.ne'
    field_simp
  have hv_tj1_ge : 2 + δ₁ ≤ v / tj1 :=
    (le_div_iff₀ (by linarith only [htj1_gt1])).mpr (by
      have h' := (le_div_iff₀ (by linarith only [hδ₁_pos] : (0 : ℝ) < 2 + δ₁)).mp htj1_le
      linarith only [h'])
  have hvt_ge : 1 + δ₁ ≤ v / t - 1 := by
    have h1 : v / tj1 ≤ v / t := div_le_div_of_nonneg_left (by linarith only [hv2]) (by linarith only [ht_ge1]) ht_hi
    linarith only [h1, hv_tj1_ge]
  have hw_ge : 1 + δ₁ / 2 ≤ w_ℓ := by
    rw [hw_eq]
    nlinarith only [hvt_ge, hlog_ratio_ge1, hδ₁_pos]
  have hw_le : w_ℓ ≤ (k' : ℝ) := by
    rw [hw_eq]
    have ht_ge_tlo : t_lo < t := htlo_le.trans_lt ht_lo
    have hvt_le : v / t - 1 ≤ ((k' + 1 : ℕ) : ℝ) / t_lo - 1 := by
      have h1 : v / t ≤ ((k' + 1 : ℕ) : ℝ) / t_lo := by
        calc v / t ≤ ((k' + 1 : ℕ) : ℝ) / t := div_le_div_of_nonneg_right hv_k (by linarith only [ht_ge1])
          _ ≤ ((k' + 1 : ℕ) : ℝ) / t_lo := div_le_div_of_nonneg_left (by positivity) (by linarith only [htlo_ge1]) ht_ge_tlo.le
      linarith only [h1]
    have hk'le4 : (k' : ℝ) ≤ 4 := by exact_mod_cast hk'4
    have hk'ge2 : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'2
    have hnum : (((k' + 1 : ℕ) : ℝ) / t_lo - 1) * (1 + ρ_small) ≤ (k' : ℝ) := by
      have htlo_pos : 0 < t_lo := by linarith only [htlo_ge1]
      have h1 : (((k' + 1 : ℕ) : ℝ) - t_lo) * (1 + ρ_small) ≤ (k' : ℝ) * t_lo := by
        rw [htlo_def]; push_cast; nlinarith only [hδ₁_pos, hδ₁16, hρ_pos, hρ_δ, hk'ge2, hk'le4]
      have hEq : (((k' + 1 : ℕ) : ℝ) / t_lo - 1) * (1 + ρ_small) =
          (((k' + 1 : ℕ) : ℝ) - t_lo) * (1 + ρ_small) / t_lo := by field_simp
      rw [hEq, div_le_iff₀ htlo_pos]
      linarith only [h1]
    have hpos1 : 0 ≤ v / t - 1 := by linarith only [hvt_ge, hδ₁_pos]
    nlinarith only [hvt_le, hlog_ratio_le, hnum, hpos1, hρ_pos]
  have hih_ℓ := h_ih ((ℓ : ℝ) - 1) hℓm1_ge w_ℓ ⟨hw_ge, hw_le⟩
  unfold roughDens at hih_ℓ
  rw [hpow_w] at hih_ℓ
  have hw_dist : |w_ℓ - (v / tj1 - 1)| < γ := by
    have hdiff1 : |v / t - v / tj1| ≤ 5 * h_t := by
      have h1 : 0 ≤ v / t - v / tj1 := sub_nonneg.mpr (div_le_div_of_nonneg_left (by linarith only [hv2]) (by linarith only [ht_ge1]) ht_hi)
      rw [abs_of_nonneg h1]
      have hEq : v / t - v / tj1 = v * (tj1 - t) / (t * tj1) := by
        have h1ne : t ≠ 0 := by linarith only [ht_ge1]
        have h2ne : tj1 ≠ 0 := by linarith only [htj1_gt1]
        field_simp
      rw [hEq, div_le_iff₀ (mul_pos (by linarith only [ht_ge1]) (by linarith only [htj1_gt1]))]
      have hdt : tj1 - t ≤ h_t := by linarith only [ht_lo, htj_step]
      have htt : 1 ≤ t * tj1 := by nlinarith only [ht_ge1, htj1_gt1]
      have hvdt : v * (tj1 - t) ≤ 5 * h_t := by
        have hdt0 : 0 ≤ tj1 - t := sub_nonneg.mpr ht_hi
        nlinarith only [hv5, hdt, hdt0]
      nlinarith only [hvdt, htt, hdt, ht_hi]
    have hdiff2 : |w_ℓ - (v / t - 1)| ≤ 5 * ρ_small := by
      rw [hw_eq]
      have h1 : (v / t - 1) * (Real.log (ℓ : ℝ) / Real.log ((ℓ : ℝ) - 1)) - (v / t - 1) =
          (v / t - 1) * (Real.log (ℓ : ℝ) / Real.log ((ℓ : ℝ) - 1) - 1) := by ring
      rw [h1, abs_mul, abs_of_nonneg (by linarith only [hvt_ge, hδ₁_pos]),
          abs_of_nonneg (by linarith only [hlog_ratio_ge1])]
      have hvt5 : v / t - 1 ≤ 5 := by
        have : v / t ≤ v := div_le_self (by linarith only [hv2]) ht_ge1.le
        linarith only [this, hv5]
      nlinarith only [hvt5, hlog_ratio_le, hlog_ratio_ge1, hvt_ge, hδ₁_pos]
    have htri := abs_sub_le w_ℓ (v / t - 1) (v / tj1 - 1)
    have hEq : (v / t - 1) - (v / tj1 - 1) = v / t - v / tj1 := by ring
    rw [hEq] at htri
    linarith only [htri, hdiff1, hdiff2, hρ_γ, h5ht_lt, hρ_pos]
  have hW_close : |cW.W w_ℓ - cW.W (v / tj1 - 1)| < η₁ := by
    have hk'5R : (k' : ℝ) ≤ 5 := by exact_mod_cast (show k' ≤ 5 by omega)
    have h1 : w_ℓ ∈ Set.Icc (1 : ℝ) 5 := ⟨by linarith only [hw_ge, hδ₁_pos], hw_le.trans hk'5R⟩
    have h2 : v / tj1 - 1 ∈ Set.Icc (1 : ℝ) 5 := by
      have hb : v / tj1 - 1 ≤ 5 := by
        have : v / tj1 ≤ v := div_le_self (by linarith only [hv2]) htj1_gt1.le
        linarith only [this, hv5]
      exact ⟨by linarith only [hv_tj1_ge, hδ₁_pos], hb⟩
    have hcl := hγ w_ℓ h1 (v / tj1 - 1) h2 (by rw [Real.dist_eq]; exact hw_dist)
    rwa [Real.dist_eq] at hcl
  have hW_ge : cW.W (v / tj1 - 1) - 2 * η₁ ≤ (phiRough (z ^ v / (ℓ : ℝ)) ((ℓ : ℝ) - 1) : ℝ) /
      ((z ^ v / (ℓ : ℝ)) / Real.log ((ℓ : ℝ) - 1)) := by
    linarith only [(abs_lt.mp hW_close).1, hih_ℓ]
  have hlog_le : Real.log ((ℓ : ℝ) - 1) ≤ Real.log (ℓ : ℝ) :=
    Real.log_le_log (by linarith only [hℓm1_ge2]) (by linarith)
  have hfac_ge : (z ^ v / Real.log z) * (Real.log z / ((ℓ : ℝ) * Real.log (ℓ : ℝ))) ≤
      (z ^ v / (ℓ : ℝ)) / Real.log ((ℓ : ℝ) - 1) := by
    have hEq : (z ^ v / Real.log z) * (Real.log z / ((ℓ : ℝ) * Real.log (ℓ : ℝ))) =
        (z ^ v / (ℓ : ℝ)) / Real.log (ℓ : ℝ) := by field_simp
    rw [hEq]
    exact div_le_div_of_nonneg_left (by positivity) hlog_ℓm1_pos hlog_le
  by_cases hpos_w : 0 ≤ cW.W (v / tj1 - 1) - 2 * η₁
  · rw [max_eq_right hpos_w]
    have hmul1 : (cW.W (v / tj1 - 1) - 2 * η₁) * ((z ^ v / (ℓ : ℝ)) / Real.log ((ℓ : ℝ) - 1)) ≤
        (phiRough (z ^ v / (ℓ : ℝ)) ((ℓ : ℝ) - 1) : ℝ) :=
      (le_div_iff₀ (div_pos (div_pos (Real.rpow_pos_of_pos hz_pos v) hℓ_pos) hlog_ℓm1_pos)).mp hW_ge
    exact (mul_le_mul_of_nonneg_left hfac_ge hpos_w).trans hmul1
  · rw [max_eq_left (le_of_not_ge hpos_w), zero_mul]
    exact Nat.cast_nonneg _

private lemma rough_ind_bin_int (cW : RoughCert)
    {v tj0 tj1 h_t δ₁ γ η₁ B_W : ℝ} {N : ℕ}
    (hv2 : 2 ≤ v) (hv5 : v ≤ 5) (hδ₁_pos : 0 < δ₁) (hη₁_nn : 0 ≤ η₁)
    (hBW_pos : 0 < B_W) (hN_pos : 0 < N)
    (htj0_ge1 : 1 ≤ tj0) (htj01 : tj0 ≤ tj1) (htj_step : tj1 - tj0 ≤ h_t)
    (htj1_le : tj1 ≤ v / (2 + δ₁)) (h5ht_lt_γ : 5 * h_t < γ)
    (hW_le : ∀ w ∈ Set.Icc (1 : ℝ) 5, cW.W w ≤ B_W)
    (hγ : ∀ x ∈ Set.Icc (1 : ℝ) 5, ∀ y ∈ Set.Icc (1 : ℝ) 5, dist x y < γ → dist (cW.W x) (cW.W y) < η₁) :
    (∫ t in tj0..tj1, cW.W (v / t - 1) / t ^ 2) -
      3 * η₁ * (1 / tj0 - 1 / tj1) - η₁ / (N : ℝ) ≤
      (1 / tj0 - 1 / tj1 - η₁ / ((N : ℝ) * B_W)) *
        max 0 (cW.W (v / tj1 - 1) - 2 * η₁) := by
  have hint_inv2 : ∫ t in tj0..tj1, (1 : ℝ) / t ^ 2 = 1 / tj0 - 1 / tj1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -t⁻¹)
      (f' := fun t => (1 : ℝ) / t ^ 2)
      (fun t ht => by
        rw [Set.uIcc_of_le htj01] at ht
        have ht_pos : 0 < t := by linarith only [htj0_ge1, ht.1]
        have hd := (hasDerivAt_inv ht_pos.ne').neg
        change HasDerivAt (fun x : ℝ => -x⁻¹) (-(-(t ^ 2)⁻¹)) t at hd
        convert hd using 1
        rw [neg_neg, one_div])
      (ii_of_icc htj01 ((continuousOn_const.div
        (continuousOn_pow 2 : ContinuousOn (fun t : ℝ => t ^ 2) (Set.Icc tj0 tj1))
        fun t ht => pow_ne_zero 2 (by linarith only [htj0_ge1, ht.1])).integrableOn_Icc))
    rw [hftc]; ring
  have htj1_ge1 : 1 ≤ tj1 := htj0_ge1.trans htj01
  have hv_tj1_ge : 2 + δ₁ ≤ v / tj1 :=
    (le_div_iff₀ (by linarith only [htj1_ge1])).mpr (by
      have h' := (le_div_iff₀ (by linarith only [hδ₁_pos] : (0 : ℝ) < 2 + δ₁)).mp htj1_le
      linarith only [h'])
  have hW_bin_ub : ∀ t ∈ Set.Icc tj0 tj1,
      cW.W (v / t - 1) ≤ cW.W (v / tj1 - 1) + η₁ := by
    intro t ht
    have ht_ge1 : 1 ≤ t := htj0_ge1.trans ht.1
    have ht_pos : 0 < t := by linarith only [ht_ge1]
    have hdist_r : |v / t - 1 - (v / tj1 - 1)| < γ := by
      have h1 : 0 ≤ v / t - v / tj1 :=
        sub_nonneg.mpr (div_le_div_of_nonneg_left (by linarith only [hv2]) ht_pos ht.2)
      have hEq : v / t - 1 - (v / tj1 - 1) = v * (tj1 - t) / (t * tj1) := by
        have hne1 : t ≠ 0 := ht_pos.ne'
        have hne2 : tj1 ≠ 0 := (by linarith only [htj1_ge1] : tj1 ≠ 0)
        field_simp; ring
      rw [hEq, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith only [hv2]) (sub_nonneg.mpr ht.2)) (by positivity))]
      have h2 : v * (tj1 - t) / (t * tj1) ≤ 5 * h_t := by
        rw [div_le_iff₀ (by positivity)]
        have hdt : tj1 - t ≤ h_t := by linarith only [ht.1, htj_step]
        have hdt0 : 0 ≤ tj1 - t := sub_nonneg.mpr ht.2
        have htt : 1 ≤ t * tj1 := by nlinarith only [ht_ge1, htj1_ge1]
        have hvdt : v * (tj1 - t) ≤ 5 * h_t := by nlinarith only [hv5, hdt, hdt0]
        nlinarith only [hvdt, htt, hdt, hdt0]
      exact h2.trans_lt h5ht_lt_γ
    have h1 : v / t - 1 ∈ Set.Icc (1 : ℝ) 5 := by
      have ha : 1 ≤ v / t - 1 := by
        have h1 : v / tj1 ≤ v / t := div_le_div_of_nonneg_left (by linarith only [hv2]) ht_pos ht.2
        linarith only [h1, hv_tj1_ge, hδ₁_pos]
      have hb : v / t - 1 ≤ 5 := by
        have : v / t ≤ v := div_le_self (by linarith only [hv2]) ht_ge1
        linarith only [this, hv5]
      exact ⟨ha, hb⟩
    have h2 : v / tj1 - 1 ∈ Set.Icc (1 : ℝ) 5 := by
      have hb : v / tj1 - 1 ≤ 5 := by
        have : v / tj1 ≤ v := div_le_self (by linarith only [hv2]) htj1_ge1
        linarith only [this, hv5]
      exact ⟨by linarith only [hv_tj1_ge, hδ₁_pos], hb⟩
    have hcl := hγ (v / t - 1) h1 (v / tj1 - 1) h2 (by rw [Real.dist_eq]; exact hdist_r)
    rw [Real.dist_eq, abs_lt] at hcl
    linarith only [hcl.2]
  have hint_cont : ContinuousOn (fun t : ℝ => cW.W (v / t - 1) / t ^ 2) (Set.Icc tj0 tj1) := by
    refine (cW.W_cont.comp (((continuousOn_const (c := v)).div continuousOn_id
      (fun (t : ℝ) ht => (by linarith only [htj0_ge1, ht.1] : t ≠ 0))).sub continuousOn_const) ?_).div
      (continuousOn_pow 2 : ContinuousOn (fun t : ℝ => t ^ 2) _)
      (fun (t : ℝ) ht => pow_ne_zero 2 (by linarith only [htj0_ge1, ht.1]))
    intro t ht
    have ht_ge1 : 1 ≤ t := htj0_ge1.trans ht.1
    have ht_pos : 0 < t := by linarith only [ht_ge1]
    have ha : 1 ≤ v / t - 1 := by
      have h1 : v / tj1 ≤ v / t := div_le_div_of_nonneg_left (by linarith only [hv2]) ht_pos ht.2
      linarith only [h1, hv_tj1_ge, hδ₁_pos]
    have hb : v / t - 1 ≤ 5 := by
      have : v / t ≤ v := div_le_self (by linarith only [hv2]) ht_ge1
      linarith only [this, hv5]
    exact ⟨ha, hb⟩
  have hint_le : ∫ t in tj0..tj1, cW.W (v / t - 1) / t ^ 2 ≤
      (cW.W (v / tj1 - 1) + η₁) * (1 / tj0 - 1 / tj1) := by
    rw [← hint_inv2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on htj01
      (ii_of_icc htj01 hint_cont.integrableOn_Icc)
      (ii_of_icc htj01 ((continuousOn_const.mul (continuousOn_const.div
        (continuousOn_pow 2 : ContinuousOn (fun t : ℝ => t ^ 2) (Set.Icc tj0 tj1))
        fun t ht => pow_ne_zero 2 (by linarith only [htj0_ge1, ht.1]))).integrableOn_Icc))
      fun t ht => by
        have h1 := hW_bin_ub t ht
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right h1 (sq_nonneg t)
  have hW_tj1_le : cW.W (v / tj1 - 1) ≤ B_W := hW_le _ ⟨by linarith only [hv_tj1_ge, hδ₁_pos], by
    have : v / tj1 ≤ v := div_le_self (by linarith only [hv2]) htj1_ge1
    linarith only [this, hv5]⟩
  have hmax_le : max 0 (cW.W (v / tj1 - 1) - 2 * η₁) ≤ B_W :=
    max_le hBW_pos.le (by linarith only [hW_tj1_le, hη₁_nn])
  have hdiff_nn : 0 ≤ 1 / tj0 - 1 / tj1 := sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith only [htj0_ge1]) htj01)
  have hηB : (η₁ / ((N : ℝ) * B_W)) * max 0 (cW.W (v / tj1 - 1) - 2 * η₁) ≤ η₁ / (N : ℝ) := by
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    calc (η₁ / ((N : ℝ) * B_W)) * max 0 (cW.W (v / tj1 - 1) - 2 * η₁)
        ≤ (η₁ / ((N : ℝ) * B_W)) * B_W := mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ = η₁ / (N : ℝ) := by field_simp
  have hge_diff : cW.W (v / tj1 - 1) - 2 * η₁ ≤ max 0 (cW.W (v / tj1 - 1) - 2 * η₁) :=
    le_max_right _ _
  nlinarith only [hint_le, hηB, hge_diff, hdiff_nn, hη₁_nn]

private lemma rough_ind_glue_sum (cW : RoughCert)
    {v t_lo h_t δ₁ η₁ sumVal : ℝ} {m N : ℕ}
    (hv2 : 2 ≤ v) (hv5 : v ≤ 5) (hδ₁_pos : 0 < δ₁) (hh_t_pos : 0 < h_t)
    (hη₁_pos : 0 < η₁) (htlo1 : 1 ≤ t_lo) (hmN : m ≤ N) (hN_pos : 0 < N)
    (hsum_nn : 0 ≤ sumVal)
    (hm_bound : m = 0 ∨ t_lo + (m : ℝ) * h_t ≤ v / (2 + δ₁))
    (hsum_bins :
      ∑ j ∈ Finset.range m,
        ((∫ t in (t_lo + (j : ℝ) * h_t)..(t_lo + ((j + 1 : ℕ) : ℝ) * h_t),
            cW.W (v / t - 1) / t ^ 2) -
          3 * η₁ * (1 / (t_lo + (j : ℝ) * h_t) - 1 / (t_lo + ((j + 1 : ℕ) : ℝ) * h_t)) -
          η₁ / (N : ℝ)) ≤ sumVal) :
    (∫ t in t_lo..(t_lo + (m : ℝ) * h_t), cW.W (v / t - 1) / t ^ 2) - 4 * η₁ ≤ sumVal := by
  set t_end : ℝ := t_lo + (m : ℝ) * h_t
  rcases hm_bound with hm0 | ht_end_le
  · have hte : t_end = t_lo := by simp only [t_end, hm0, Nat.cast_zero, zero_mul, add_zero]
    rw [hte, intervalIntegral.integral_same]
    linarith only [hsum_nn, hη₁_pos]
  · have hcont_all : ContinuousOn (fun t : ℝ => cW.W (v / t - 1) / t ^ 2) (Set.Icc t_lo t_end) := by
      refine (cW.W_cont.comp (((continuousOn_const (c := v)).div continuousOn_id
        (fun (t : ℝ) ht => (by linarith only [htlo1, ht.1] : t ≠ 0))).sub continuousOn_const) ?_).div
        (continuousOn_pow 2 : ContinuousOn (fun t : ℝ => t ^ 2) _)
        (fun (t : ℝ) ht => pow_ne_zero 2 (by linarith only [htlo1, ht.1]))
      intro t ht
      have ht_ge1 : 1 ≤ t := htlo1.trans ht.1
      have ht_pos : 0 < t := by linarith only [ht_ge1]
      have ht_end_ge1 : 1 ≤ t_end := htlo1.trans (le_add_of_nonneg_right (by positivity))
      have ha : 1 ≤ v / t - 1 := by
        have h1 : v / t_end ≤ v / t := div_le_div_of_nonneg_left (by linarith only [hv2]) ht_pos ht.2
        have h2 : 2 + δ₁ ≤ v / t_end := (le_div_iff₀ (by linarith only [ht_end_ge1])).mpr (by
          have h' := (le_div_iff₀ (by linarith only [hδ₁_pos] : (0 : ℝ) < 2 + δ₁)).mp ht_end_le
          linarith only [h'])
        linarith only [h1, h2, hδ₁_pos]
      have hb : v / t - 1 ≤ 5 := by
        have h1 : v / t ≤ v := div_le_self (by linarith only [hv2]) ht_ge1
        linarith only [h1, hv5]
      exact ⟨ha, hb⟩
    have hint_split : ∀ r : ℕ, r ≤ m →
        ∫ t in t_lo..(t_lo + (r : ℝ) * h_t), cW.W (v / t - 1) / t ^ 2 =
          ∑ j ∈ Finset.range r,
            ∫ t in (t_lo + (j : ℝ) * h_t)..(t_lo + ((j + 1 : ℕ) : ℝ) * h_t),
              cW.W (v / t - 1) / t ^ 2 := by
      intro r hr
      induction r with
      | zero => simp
      | succ q ihq =>
        rw [Finset.sum_range_succ, ← ihq (by omega)]
        have hq1 : t_lo ≤ t_lo + (q : ℝ) * h_t := le_add_of_nonneg_right (by positivity)
        have hq2 : t_lo + (q : ℝ) * h_t ≤ t_lo + ((q + 1 : ℕ) : ℝ) * h_t := by
          push_cast; linarith only [hh_t_pos]
        have hq3 : t_lo + ((q + 1 : ℕ) : ℝ) * h_t ≤ t_end := by
          have hqr : ((q + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
          have hmul := mul_le_mul_of_nonneg_right hqr hh_t_pos.le
          simp only [t_end]; linarith only [hmul]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (cont_ii hcont_all le_rfl (hq2.trans hq3) hq1)
          (cont_ii hcont_all hq1 hq3 hq2)).symm
    have htel : ∀ r : ℕ, ∑ j ∈ Finset.range r,
        (1 / (t_lo + (j : ℝ) * h_t) - 1 / (t_lo + ((j + 1 : ℕ) : ℝ) * h_t)) =
        1 / t_lo - 1 / (t_lo + (r : ℝ) * h_t) := by
      intro r
      induction r with
      | zero => simp
      | succ q ihq => rw [Finset.sum_range_succ, ihq]; push_cast; ring
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_bins
    rw [← hint_split m le_rfl, ← Finset.mul_sum, htel m] at hsum_bins
    have ht_end_pos : 0 < t_end := lt_of_lt_of_le (by linarith only [htlo1])
      (le_add_of_nonneg_right (by positivity))
    have htel_le1 : 1 / t_lo - 1 / t_end ≤ 1 := by
      have h1 : 1 / t_lo ≤ 1 := div_le_one_of_le₀ htlo1 (by linarith only [htlo1])
      have h2 : 0 ≤ 1 / t_end := by positivity
      linarith only [h1, h2]
    have hmN_le : (m : ℝ) * (η₁ / (N : ℝ)) ≤ η₁ := by
      have hmR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      calc (m : ℝ) * (η₁ / (N : ℝ)) ≤ (N : ℝ) * (η₁ / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hmR (by positivity)
        _ = η₁ := by field_simp [hNpos.ne']
    have h3η : 3 * η₁ * (1 / t_lo - 1 / t_end) ≤ 3 * η₁ := by nlinarith only [hη₁_pos, htel_le1]
    linarith only [hsum_bins, h3η, hmN_le]

private lemma rough_ind_int_to_W (cW : RoughCert)
    {v t_lo t_end h_t δ₁ η₁ B_W : ℝ}
    (hv2 : 2 ≤ v) (hv5 : v ≤ 5) (hδ₁_pos : 0 < δ₁) (hδ16 : δ₁ ≤ 1 / 16)
    (hh_t_pos : 0 < h_t) (hη₁_pos : 0 < η₁) (hBW_pos : 0 < B_W)
    (htlo_eq : t_lo = 1 + δ₁ / 2)
    (hW_le : ∀ w ∈ Set.Icc (1 : ℝ) 5, cW.W w ≤ B_W)
    (hδB : 4 * B_W * δ₁ ≤ η₁) (h5htB : 5 * B_W * h_t ≤ 3 * η₁)
    (hcase : (v / (2 + δ₁) ≤ t_lo ∧ t_end = t_lo) ∨
             (t_lo ≤ t_end ∧ t_end ≤ v / (2 + δ₁) ∧ v / (2 + δ₁) ≤ t_end + h_t)) :
    (1 / v) * (∫ r in (1 : ℝ)..(v - 1), cW.W r) - 4 * η₁ ≤
      ∫ t in t_lo..t_end, cW.W (v / t - 1) / t ^ 2 := by
  have htlo1 : 1 ≤ t_lo := by linarith only [htlo_eq, hδ₁_pos]
  have ht_lo_pos : 0 < t_lo := by linarith only [htlo1]
  have h1v : 1 / v ≤ 1 := div_le_one_of_le₀ (by linarith only [hv2]) (by linarith only [hv2])
  have h1v_nn : 0 ≤ 1 / v := by positivity
  rcases hcase with ⟨hv_small, hte⟩ | ⟨ht_end_ge, ht_end_le_v2, ht_end_ub⟩
  · rw [hte, intervalIntegral.integral_same]
    have hv_ub : v - 1 ≤ 1 + 3 * δ₁ := by
      have h1 := (div_le_iff₀ (by linarith only [hδ₁_pos] : (0 : ℝ) < 2 + δ₁)).mp hv_small
      nlinarith only [h1, htlo_eq, hδ₁_pos, hδ16]
    have hint_ub : ∫ r in (1 : ℝ)..(v - 1), cW.W r ≤ 3 * B_W * δ₁ := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := (1 : ℝ)) (b := v - 1)
        (by linarith only [hv2])
        (cont_ii cW.W_cont le_rfl (by linarith only [hv5]) (by linarith only [hv2]))
        (intervalIntegrable_const (c := B_W))
        fun r hr => hW_le r ⟨hr.1, hr.2.trans (by linarith only [hv5])⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      nlinarith only [hmono, hv_ub, hBW_pos]
    have hint_nn : 0 ≤ ∫ r in (1 : ℝ)..(v - 1), cW.W r :=
      intervalIntegral.integral_nonneg (by linarith only [hv2]) fun r hr =>
        cW.W_nonneg r ⟨hr.1, hr.2.trans (by linarith only [hv5])⟩
    have hdiv_le : (1 / v) * (∫ r in (1 : ℝ)..(v - 1), cW.W r) ≤ ∫ r in (1 : ℝ)..(v - 1), cW.W r := by
      nlinarith only [hint_nn, h1v]
    nlinarith only [hdiv_le, hint_ub, hδB, hBW_pos, hδ₁_pos, hη₁_pos]
  · set r_lo : ℝ := v / t_end - 1
    set r_hi : ℝ := v / t_lo - 1
    have ht_end_ge1 : 1 ≤ t_end := htlo1.trans ht_end_ge
    have ht_end_pos : 0 < t_end := by linarith only [ht_end_ge1]
    have hr_lo_ge1 : 1 ≤ r_lo := by
      have h1 : 2 + δ₁ ≤ v / t_end := (le_div_iff₀ ht_end_pos).mpr (by
        have h' := (le_div_iff₀ (by linarith only [hδ₁_pos] : (0 : ℝ) < 2 + δ₁)).mp ht_end_le_v2
        linarith only [h'])
      simp only [r_lo]; linarith only [h1, hδ₁_pos]
    have hr_le : r_lo ≤ r_hi := by
      have h1 := div_le_div_of_nonneg_left (by linarith only [hv2]) ht_lo_pos ht_end_ge
      simp only [r_lo, r_hi]; linarith only [h1]
    have hr_hi_le : r_hi ≤ v - 1 := by
      have h1 : v / t_lo ≤ v := div_le_self (by linarith only [hv2]) htlo1
      simp only [r_hi]; linarith only [h1]
    have hchg : ∫ t in t_lo..t_end, cW.W (v / t - 1) / t ^ 2 =
        (1 / v) * ∫ r in r_lo..r_hi, cW.W r := by
      have hsub := intervalIntegral.integral_comp_mul_deriv'
        (f := fun t : ℝ => v / t - 1) (f' := fun t : ℝ => -v / t ^ 2) (g := cW.W)
        (a := t_lo) (b := t_end)
        (fun t ht => by
          rw [Set.uIcc_of_le ht_end_ge] at ht
          have htp : 0 < t := ht_lo_pos.trans_le ht.1
          have h1 := ((hasDerivAt_inv htp.ne').const_mul v).sub_const 1
          convert h1 using 1 <;> ring)
        ((continuousOn_const (c := -v)).div (continuousOn_pow 2 : ContinuousOn (fun t : ℝ => t ^ 2) _)
          (fun (t : ℝ) ht => by
            rw [Set.uIcc_of_le ht_end_ge] at ht
            exact pow_ne_zero 2 (ht_lo_pos.trans_le ht.1).ne'))
        (cW.W_cont.mono (t := (fun t : ℝ => v / t - 1) '' Set.uIcc t_lo t_end) fun r hr => by
          rcases hr with ⟨t, ht, rfl⟩
          rw [Set.uIcc_of_le ht_end_ge] at ht
          have htp : 0 < t := ht_lo_pos.trans_le ht.1
          have h1 : r_lo ≤ v / t - 1 := by
            have := div_le_div_of_nonneg_left (by linarith only [hv2]) htp ht.2
            simp only [r_lo]; linarith only [this]
          have h2 : v / t - 1 ≤ r_hi := by
            have := div_le_div_of_nonneg_left (by linarith only [hv2]) ht_lo_pos ht.1
            simp only [r_hi]; linarith only [this]
          exact ⟨hr_lo_ge1.trans h1, h2.trans (hr_hi_le.trans (by linarith only [hv5]))⟩)
      have hsym : ∫ r in r_hi..r_lo, cW.W r = -(∫ r in r_lo..r_hi, cW.W r) :=
        intervalIntegral.integral_symm r_lo r_hi
      have hlhs_eq : ∫ t in t_lo..t_end, cW.W (v / t - 1) * (-v / t ^ 2) =
          (-v) * ∫ t in t_lo..t_end, cW.W (v / t - 1) / t ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => by ring
      simp only [Function.comp_apply] at hsub
      rw [hlhs_eq, show ∫ x in (v / t_lo - 1)..(v / t_end - 1), cW.W x =
          ∫ r in r_hi..r_lo, cW.W r from rfl, hsym] at hsub
      have hv_ne : v ≠ 0 := by linarith only [hv2]
      have hEq : v * ∫ t in t_lo..t_end, cW.W (v / t - 1) / t ^ 2 = ∫ r in r_lo..r_hi, cW.W r := by
        linarith only [hsub]
      rw [← hEq]; field_simp [hv_ne]
    rw [hchg]
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (1 : ℝ)) (b := r_lo) (c := r_hi)
      (cont_ii cW.W_cont le_rfl (hr_le.trans (hr_hi_le.trans (by linarith only [hv5]))) hr_lo_ge1)
      (cont_ii cW.W_cont hr_lo_ge1 (hr_hi_le.trans (by linarith only [hv5])) hr_le)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (1 : ℝ)) (b := r_hi) (c := v - 1)
      (cont_ii cW.W_cont le_rfl (hr_hi_le.trans (by linarith only [hv5])) (hr_lo_ge1.trans hr_le))
      (cont_ii cW.W_cont (hr_lo_ge1.trans hr_le) (by linarith only [hv5]) hr_hi_le)
    have hr_lo_ub : r_lo - 1 ≤ δ₁ + 5 * h_t := by
      have h1 : v ≤ (2 + δ₁) * (t_end + h_t) := by
        have h' := (div_le_iff₀ (by linarith only [hδ₁_pos] : (0 : ℝ) < 2 + δ₁)).mp ht_end_ub
        linarith only [h']
      have h2 : v / t_end ≤ 2 + δ₁ + (2 + δ₁) * h_t / t_end := by
        rw [div_le_iff₀ ht_end_pos]
        have hEq : (2 + δ₁ + (2 + δ₁) * h_t / t_end) * t_end = (2 + δ₁) * (t_end + h_t) := by
          field_simp [ht_end_pos.ne']
        linarith only [h1, hEq]
      have h3 : (2 + δ₁) * h_t / t_end ≤ 5 * h_t := by
        calc (2 + δ₁) * h_t / t_end ≤ (2 + δ₁) * h_t := div_le_self (by positivity) ht_end_ge1
          _ ≤ 5 * h_t := by nlinarith only [hδ16, hh_t_pos]
      simp only [r_lo]; linarith only [h2, h3]
    have hr_hi_lb : (v - 1) - r_hi ≤ 3 * δ₁ := by
      have h1 : v - v / (1 + δ₁ / 2) = v * (δ₁ / 2) / (1 + δ₁ / 2) := by
        have hne : 1 + δ₁ / 2 ≠ 0 := by linarith only [hδ₁_pos]
        field_simp [hne]; ring
      have h2 : v * (δ₁ / 2) / (1 + δ₁ / 2) ≤ 3 * δ₁ := by
        calc v * (δ₁ / 2) / (1 + δ₁ / 2) ≤ v * (δ₁ / 2) :=
              div_le_self (by positivity) (by linarith only [hδ₁_pos])
          _ ≤ 3 * δ₁ := by nlinarith only [hv5, hδ₁_pos]
      simp only [r_hi, htlo_eq]; linarith only [h1, h2]
    have htail1 : ∫ r in (1 : ℝ)..r_lo, cW.W r ≤ B_W * (δ₁ + 5 * h_t) := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hr_lo_ge1
        (cont_ii cW.W_cont le_rfl (hr_le.trans (hr_hi_le.trans (by linarith only [hv5]))) hr_lo_ge1)
        (intervalIntegrable_const (c := B_W))
        fun r hr => hW_le r ⟨hr.1, hr.2.trans (hr_le.trans (hr_hi_le.trans (by linarith only [hv5])))⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      nlinarith only [hmono, hr_lo_ub, hBW_pos]
    have htail2 : ∫ r in r_hi..(v - 1), cW.W r ≤ B_W * (3 * δ₁) := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hr_hi_le
        (cont_ii cW.W_cont (hr_lo_ge1.trans hr_le) (by linarith only [hv5]) hr_hi_le)
        (intervalIntegrable_const (c := B_W))
        fun r hr => hW_le r ⟨(hr_lo_ge1.trans hr_le).trans hr.1, hr.2.trans (by linarith only [hv5])⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      nlinarith only [hmono, hr_hi_lb, hBW_pos]
    have hloss_small : (1 / v) * (B_W * (δ₁ + 5 * h_t) + B_W * (3 * δ₁)) ≤ 4 * η₁ := by
      have hsum_nn : 0 ≤ B_W * (δ₁ + 5 * h_t) + B_W * (3 * δ₁) := by positivity
      have hsum_le : B_W * (δ₁ + 5 * h_t) + B_W * (3 * δ₁) ≤ 4 * η₁ := by linarith only [hδB, h5htB]
      nlinarith only [hsum_nn, hsum_le, h1v]
    have htot_eq : ∫ r in (1 : ℝ)..(v - 1), cW.W r =
        (∫ r in (1 : ℝ)..r_lo, cW.W r) + (∫ r in r_lo..r_hi, cW.W r) +
          (∫ r in r_hi..(v - 1), cW.W r) := by linarith only [hsp1, hsp2]
    rw [htot_eq]
    nlinarith only [htail1, htail2, hloss_small, h1v_nn]

theorem rough_uniform_lower (cW : RoughCert) {δ₀ ε : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀4 : δ₀ < 1 / 4) (hε : 0 < ε) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z → ∀ v ∈ Set.Icc (1 + δ₀) 5,
      cW.W v - ε ≤ roughDens z v := by
  have hcomp : IsCompact (Set.Icc (1 : ℝ) 5) := isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hcomp.exists_bound_of_continuousOn cW.W_cont
  set B_W : ℝ := max B₀ 1
  have hBW_pos : 0 < B_W := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hW_le : ∀ v ∈ Set.Icc (1 : ℝ) 5, cW.W v ≤ B_W := fun v hv => by
    have h1 := hB₀ v hv
    rw [Real.norm_eq_abs] at h1
    exact ((le_abs_self _).trans h1).trans (le_max_left _ _)
  have hstep : ∀ k : ℕ, 2 ≤ k → k ≤ 5 →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η →
      ∃ Z : ℝ, 2 ≤ Z ∧ ∀ z : ℝ, Z ≤ z → ∀ v ∈ Set.Icc (1 + δ) (k : ℝ),
        cW.W v - η ≤ roughDens z v := by
    intro k hk2 hk5
    induction k with
    | zero => omega
    | succ k' ih =>
      intro δ hδ hδ4 η hη
      by_cases hk'1 : k' = 1
      ·
        subst hk'1
        obtain ⟨Z, hZ2, hZ⟩ := prime_count_band_lower hδ hη
        refine ⟨Z, hZ2, fun z hz v hv => ?_⟩
        have hz2 : 2 ≤ z := hZ2.trans hz
        have hzv : z ≤ z ^ v := by
          calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
            _ ≤ z ^ v := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hv.1])
        have hprime_le : (((Finset.Ioc ⌊z⌋₊ ⌊z ^ v⌋₊).filter Nat.Prime).card : ℝ) ≤
            (phiRough (z ^ v) z : ℝ) := by
          have h1 := phiRough_ge_primes_add_sum (by linarith : 1 ≤ z) hzv
          have h2 : ((Finset.Ioc ⌊z⌋₊ ⌊z ^ v⌋₊).filter Nat.Prime).card ≤ phiRough (z ^ v) z := by omega
          exact_mod_cast h2
        have hden_pos : 0 < z ^ v / Real.log z :=
          div_pos (Real.rpow_pos_of_pos (by linarith) v) (Real.log_pos (by linarith))
        have hdiv_le := div_le_div_of_nonneg_right hprime_le hden_pos.le
        have hv15 : v ∈ Set.Icc (1 + δ) 5 := ⟨hv.1, by norm_num at hv; linarith [hv.2]⟩
        have hp := hZ z hz v hv15
        have hW_inv : cW.W v ≤ 1 / v := by
          have h1 := cW.W_le_inv v ⟨by linarith [hv.1], by norm_num at hv; exact hv.2⟩
          rw [le_div_iff₀ (by linarith [hv.1])]
          linarith
        unfold roughDens
        linarith
      ·
        have hk'2 : 2 ≤ k' := by omega
        have hk'5 : k' ≤ 5 := by omega
        have huc := hcomp.uniformContinuousOn_of_continuous cW.W_cont
        set δ₁ : ℝ := min (min (η / (100 * B_W)) (δ / 2)) (1 / 16)
        have hδ₁_pos : 0 < δ₁ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
        have hδ₁_le4 : δ₁ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
        obtain ⟨γ, hγ_pos, hγ⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 16) (by positivity)
        set t_lo : ℝ := 1 + δ₁ / 2
        set t_hi : ℝ := ((k' + 1 : ℕ) : ℝ) / 2
        have ht_lt : t_lo < t_hi := by
          have hk3 : (3 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k' + 1 by omega)
          have hδ16 : δ₁ ≤ 1 / 16 := min_le_right _ _
          simp only [t_lo, t_hi]; linarith
        obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (max (20 * (t_hi - t_lo) / γ) (40 * B_W * (t_hi - t_lo) / η)) 4)
        have hN_pos : 0 < N := by
          have : (4 : ℝ) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
          exact_mod_cast (by linarith : (0 : ℝ) < (N : ℝ))
        set h_t : ℝ := (t_hi - t_lo) / (N : ℝ)
        have hh_t_pos : 0 < h_t := div_pos (sub_pos.mpr ht_lt) (by positivity)
        have h5ht_lt_γ : 5 * h_t < γ := by
          have h1 : 20 * (t_hi - t_lo) / γ < (N : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hN_gt
          have h2 : 20 * (t_hi - t_lo) < γ * (N : ℝ) := by linarith [(div_lt_iff₀ hγ_pos).mp h1]
          rw [show h_t = (t_hi - t_lo) / (N : ℝ) from rfl, mul_div_assoc', div_lt_iff₀ (by positivity)]
          linarith
        have hBW_ht : B_W * h_t < η / 32 := by
          have h1 : 40 * B_W * (t_hi - t_lo) / η < (N : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hN_gt
          have h2 : 40 * (B_W * (t_hi - t_lo)) < η * (N : ℝ) := by
            have h' := (div_lt_iff₀ hη).mp h1
            linarith [show 40 * B_W * (t_hi - t_lo) = 40 * (B_W * (t_hi - t_lo)) by ring]
          rw [show h_t = (t_hi - t_lo) / (N : ℝ) from rfl, mul_div_assoc', div_lt_iff₀ (by positivity)]
          have hNη_pos : 0 < η * (N : ℝ) := mul_pos hη (by positivity)
          linarith [show η / 32 * (N : ℝ) = η * (N : ℝ) / 32 by ring]
        set η₁ : ℝ := η / 16
        obtain ⟨Z_ih, hZ_ih2, h_ih⟩ := ih hk'2 hk'5 (δ₁ / 2) (by positivity) (by linarith) η₁ (by positivity)
        obtain ⟨Z_pr, hZ_pr2, h_pr⟩ := prime_count_band_lower hδ (show 0 < η₁ by positivity)
        have hbin_lim : ∀ j ∈ Finset.range N,
            ∃ Zj : ℝ, ∀ z : ℝ, Zj ≤ z →
              (1 / (t_lo + (j : ℝ) * h_t) - 1 / (t_lo + ((j + 1 : ℕ) : ℝ) * h_t)) - η₁ / ((N : ℝ) * B_W) ≤
                Real.log z * ∑ ℓ ∈ (Finset.Ioc ⌊z ^ (t_lo + (j : ℝ) * h_t)⌋₊
                    ⌊z ^ (t_lo + ((j + 1 : ℕ) : ℝ) * h_t)⌋₊).filter Nat.Prime,
                  (1 : ℝ) / ((ℓ : ℝ) * Real.log (ℓ : ℝ)) := by
          intro j _
          have ha_j : 0 < t_lo + (j : ℝ) * h_t := by simp only [t_lo]; positivity
          have hab_j : t_lo + (j : ℝ) * h_t < t_lo + ((j + 1 : ℕ) : ℝ) * h_t := by push_cast; linarith
          obtain ⟨Zj, hZj⟩ := Metric.tendsto_atTop.mp (tendsto_sum_inv_prime_mul_log ha_j hab_j)
            (η₁ / ((N : ℝ) * B_W)) (by positivity)
          refine ⟨Zj, fun z hz => ?_⟩
          have hd := hZj z hz
          rw [Real.dist_eq, abs_lt] at hd
          linarith
        have hZ_bins : ∃ Zb : ℝ, ∀ j ∈ Finset.range N, ∀ z : ℝ, Zb ≤ z →
            (1 / (t_lo + (j : ℝ) * h_t) - 1 / (t_lo + ((j + 1 : ℕ) : ℝ) * h_t)) - η₁ / ((N : ℝ) * B_W) ≤
              Real.log z * ∑ ℓ ∈ (Finset.Ioc ⌊z ^ (t_lo + (j : ℝ) * h_t)⌋₊
                  ⌊z ^ (t_lo + ((j + 1 : ℕ) : ℝ) * h_t)⌋₊).filter Nat.Prime,
                (1 : ℝ) / ((ℓ : ℝ) * Real.log (ℓ : ℝ)) := by
          choose Zf hZf using hbin_lim
          refine ⟨(Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN_pos⟩
              (fun j => if hj : j ∈ Finset.range N then Zf j hj else 0),
            fun j hj z hz => hZf j hj z ?_⟩
          have hle := Finset.le_sup'
            (f := fun i => if hi : i ∈ Finset.range N then Zf i hi else 0) hj
          rw [dite_eq_left hj] at hle
          exact hle.trans hz
        obtain ⟨Z_bins, hZb⟩ := hZ_bins
        set ρ_small : ℝ := min (δ₁ / 40) (γ / 40)
        have hρ_pos : 0 < ρ_small := lt_min (by positivity) (by positivity)
        set Z_log : ℝ := max (Z_ih + 2) (Real.exp (2 / ρ_small) + 2)
        refine ⟨max (max (max Z_ih Z_pr) Z_bins) (max Z_log 4),
          (by norm_num : (2 : ℝ) ≤ 4).trans ((le_max_right _ _).trans (le_max_right _ _)),
          fun z hz v hv => ?_⟩
        have hz_ih : Z_ih ≤ z := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hz))
        have hz_pr : Z_pr ≤ z := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hz))
        have hz_bins : Z_bins ≤ z := (le_max_right _ _).trans ((le_max_left _ _).trans hz)
        have hz_log : Z_log ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
        have hz4 : 4 ≤ z := (le_max_right _ _).trans ((le_max_right _ _).trans hz)
        have hz_pos : 0 < z := by linarith
        have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
        by_cases hv_old : v ≤ (k' : ℝ)
        · have hδ1_le : δ₁ / 2 ≤ δ := by
            have h1 : δ₁ ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
            linarith
          have hprev := h_ih z hz_ih v ⟨by linarith [hv.1, hδ1_le], hv_old⟩
          have hη₁_le : η₁ ≤ η := by simp only [η₁]; linarith
          linarith
        · push Not at hv_old
          have hv2 : 2 ≤ v := by
            have : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'2
            linarith
          have hv5 : v ≤ 5 := by
            have : ((k' + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hk5
            linarith [hv.2]
          have hzv_ge_z : z ≤ z ^ v := by
            calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
              _ ≤ z ^ v := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          set J := (Finset.range N).filter (fun j => t_lo + ((j + 1 : ℕ) : ℝ) * h_t ≤ v / (2 + δ₁))
          let Lbin : ℕ → Finset ℕ := fun j =>
            (Finset.Ioc ⌊z ^ (t_lo + (j : ℝ) * h_t)⌋₊
              ⌊z ^ (t_lo + ((j + 1 : ℕ) : ℝ) * h_t)⌋₊).filter Nat.Prime
          have hsub_L : J.biUnion Lbin ⊆ (Finset.Ioc ⌊z⌋₊ ⌊Real.sqrt (z ^ v)⌋₊).filter Nat.Prime := by
            intro ℓ hℓ
            simp only [Finset.mem_biUnion, J, Lbin, Finset.mem_filter, Finset.mem_range,
              Finset.mem_Ioc] at hℓ ⊢
            rcases hℓ with ⟨j, ⟨_, hjv⟩, ⟨hlo, hhi⟩, hp⟩
            refine ⟨⟨?_, ?_⟩, hp⟩
            · have hz_le : z ≤ z ^ (t_lo + (j : ℝ) * h_t) := by
                calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
                  _ ≤ z ^ (t_lo + (j : ℝ) * h_t) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith)
                      (by simp only [t_lo]; linarith [show 0 ≤ (j : ℝ) * h_t by positivity])
              exact (Nat.floor_mono hz_le).trans_lt hlo
            · have hsqrt : Real.sqrt (z ^ v) = z ^ (v / 2) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hz_pos.le]; ring_nf
              rw [hsqrt]
              have hexp : t_lo + ((j + 1 : ℕ) : ℝ) * h_t ≤ v / 2 :=
                hjv.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith))
              exact hhi.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp))
          have hdisj_L : Set.PairwiseDisjoint (J : Set ℕ) Lbin := by
            intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_left]
            intro ℓ hli hlj
            simp only [Lbin, Finset.mem_filter, Finset.mem_Ioc] at hli hlj
            rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
            · have hijR : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
              have hexp : t_lo + ((i + 1 : ℕ) : ℝ) * h_t ≤ t_lo + (j : ℝ) * h_t :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hijR hh_t_pos.le)
              have hle : ⌊z ^ (t_lo + ((i + 1 : ℕ) : ℝ) * h_t)⌋₊ ≤ ⌊z ^ (t_lo + (j : ℝ) * h_t)⌋₊ :=
                Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hz4]) hexp)
              omega
            · have hjiR : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlt
              have hexp : t_lo + ((j + 1 : ℕ) : ℝ) * h_t ≤ t_lo + (i : ℝ) * h_t :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hjiR hh_t_pos.le)
              have hle : ⌊z ^ (t_lo + ((j + 1 : ℕ) : ℝ) * h_t)⌋₊ ≤ ⌊z ^ (t_lo + (i : ℝ) * h_t)⌋₊ :=
                Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hz4]) hexp)
              omega
          have hbuch := phiRough_ge_primes_add_sum (by linarith : 1 ≤ z) hzv_ge_z
          have hsum_le :
              (((Finset.Ioc ⌊z⌋₊ ⌊z ^ v⌋₊).filter Nat.Prime).card : ℝ) +
                ∑ j ∈ J, ∑ ℓ ∈ Lbin j, (phiRough (z ^ v / (ℓ : ℝ)) ((ℓ : ℝ) - 1) : ℝ) ≤
              (phiRough (z ^ v) z : ℝ) := by
            have hnat : ((Finset.Ioc ⌊z⌋₊ ⌊z ^ v⌋₊).filter Nat.Prime).card +
                ∑ j ∈ J, ∑ ℓ ∈ Lbin j, phiRough (z ^ v / (ℓ : ℝ)) ((ℓ : ℝ) - 1) ≤
                phiRough (z ^ v) z := by
              rw [← Finset.sum_biUnion hdisj_L]
              exact (Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub_L) _).trans hbuch
            exact_mod_cast hnat
          have hbin_each : ∀ j ∈ J,
              (1 / (t_lo + (j : ℝ) * h_t) - 1 / (t_lo + ((j + 1 : ℕ) : ℝ) * h_t) - η₁ / ((N : ℝ) * B_W)) *
                max 0 (cW.W (v / (t_lo + ((j + 1 : ℕ) : ℝ) * h_t) - 1) - 2 * η₁) ≤
              (∑ ℓ ∈ Lbin j, (phiRough (z ^ v / (ℓ : ℝ)) ((ℓ : ℝ) - 1) : ℝ)) / (z ^ v / Real.log z) := by
            intro j hj
            simp only [J, Finset.mem_filter, Finset.mem_range] at hj
            have hsum_j := hZb j (Finset.mem_range.mpr hj.1) z hz_bins
            set tj0 := t_lo + (j : ℝ) * h_t
            set tj1 := t_lo + ((j + 1 : ℕ) : ℝ) * h_t
            have h5ht_half : 5 * h_t < γ / 2 := by
              have h1 : 20 * (t_hi - t_lo) / γ < (N : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hN_gt
              have h2 : 20 * (t_hi - t_lo) < γ * (N : ℝ) := by linarith [(div_lt_iff₀ hγ_pos).mp h1]
              rw [show h_t = (t_hi - t_lo) / (N : ℝ) from rfl, mul_div_assoc', div_lt_iff₀ (by positivity)]
              linarith
            have hℓ_lb : ∀ ℓ ∈ Lbin j,
                max 0 (cW.W (v / tj1 - 1) - 2 * η₁) *
                  ((z ^ v / Real.log z) * (Real.log z / ((ℓ : ℝ) * Real.log (ℓ : ℝ)))) ≤
                (phiRough (z ^ v / (ℓ : ℝ)) ((ℓ : ℝ) - 1) : ℝ) := by
              intro ℓ hℓ
              simp only [Lbin, Finset.mem_filter, Finset.mem_Ioc] at hℓ
              have htj_step : tj1 - tj0 ≤ h_t := by
                have heq : tj1 - tj0 = h_t := by simp only [tj0, tj1]; push_cast; ring
                linarith only [heq]
              exact rough_ind_ell_lb cW hk'2 (by omega) hZ_ih2 hz4 hv2 hv5 hv.2 hδ₁_pos
                (min_le_right _ _) hρ_pos (min_le_left _ _) (min_le_right _ _) rfl
                (le_add_of_nonneg_right (by positivity))
                htj_step hj.2 h5ht_half
                ((le_max_left _ _).trans hz_log) ((le_max_right _ _).trans hz_log)
                hγ h_ih hℓ.1.1 hℓ.1.2
            have hsum_ℓ := Finset.sum_le_sum hℓ_lb
            rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_ℓ
            have hden_pos : 0 < z ^ v / Real.log z := div_pos (Real.rpow_pos_of_pos hz_pos v) hlogz_pos
            have hdiv := div_le_div_of_nonneg_right hsum_ℓ hden_pos.le
            have hsimp : max 0 (cW.W (v / tj1 - 1) - 2 * η₁) *
                ((z ^ v / Real.log z) * ∑ ℓ ∈ Lbin j, Real.log z / ((ℓ : ℝ) * Real.log (ℓ : ℝ))) /
                (z ^ v / Real.log z) =
                (Real.log z * ∑ ℓ ∈ Lbin j, (1 : ℝ) / ((ℓ : ℝ) * Real.log (ℓ : ℝ))) *
                  max 0 (cW.W (v / tj1 - 1) - 2 * η₁) := by
              have h2 : ∑ ℓ ∈ Lbin j, Real.log z / ((ℓ : ℝ) * Real.log (ℓ : ℝ)) =
                  Real.log z * ∑ ℓ ∈ Lbin j, (1 : ℝ) / ((ℓ : ℝ) * Real.log (ℓ : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ℓ _ => by ring
              rw [h2]; field_simp
            rw [hsimp] at hdiv
            exact (mul_le_mul_of_nonneg_right hsum_j (le_max_left _ _)).trans hdiv
          have hJ_sum := Finset.sum_le_sum hbin_each
          rw [← Finset.sum_div] at hJ_sum
          have hJ_int : ∀ j ∈ J,
              (∫ t in (t_lo + (j : ℝ) * h_t)..(t_lo + ((j + 1 : ℕ) : ℝ) * h_t),
                cW.W (v / t - 1) / t ^ 2) -
              3 * η₁ * (1 / (t_lo + (j : ℝ) * h_t) - 1 / (t_lo + ((j + 1 : ℕ) : ℝ) * h_t)) -
              η₁ / (N : ℝ) ≤
              (1 / (t_lo + (j : ℝ) * h_t) - 1 / (t_lo + ((j + 1 : ℕ) : ℝ) * h_t) - η₁ / ((N : ℝ) * B_W)) *
                max 0 (cW.W (v / (t_lo + ((j + 1 : ℕ) : ℝ) * h_t) - 1) - 2 * η₁) := by
            intro j hj
            simp only [J, Finset.mem_filter, Finset.mem_range] at hj
            set tj0 := t_lo + (j : ℝ) * h_t
            set tj1 := t_lo + ((j + 1 : ℕ) : ℝ) * h_t
            have htj0_ge1 : 1 ≤ tj0 := by
              have h1 : (1 : ℝ) ≤ t_lo := by simp only [t_lo]; linarith
              linarith [h1, show 0 ≤ (j : ℝ) * h_t by positivity]
            have htj_eq : tj1 - tj0 = h_t := by simp only [tj0, tj1]; push_cast; ring
            exact rough_ind_bin_int cW hv2 hv5 hδ₁_pos (by positivity) hBW_pos hN_pos
              htj0_ge1 (by linarith only [htj_eq, hh_t_pos]) (by linarith only [htj_eq])
              hj.2 h5ht_lt_γ hW_le hγ
          set m : ℕ := J.card
          have hJ_eq_range : J = Finset.range m := by
            have hdown : ∀ a b : ℕ, a < b → b ∈ J → a ∈ J := by
              intro a b hab hb
              simp only [J, Finset.mem_filter, Finset.mem_range] at hb ⊢
              refine ⟨hab.trans hb.1, ?_⟩
              have hle : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (show a + 1 ≤ b + 1 by omega)
              nlinarith
            ext j
            simp only [Finset.mem_range]
            constructor
            · intro hj
              have hsub : Finset.range (j + 1) ⊆ J := fun a ha => by
                by_cases haj : a = j
                · rwa [haj]
                · exact hdown a j (by have := Finset.mem_range.mp ha; omega) hj
              have hc := Finset.card_le_card hsub
              rw [Finset.card_range] at hc
              omega
            · intro hjm
              by_contra hnot
              have hsub : J ⊆ Finset.range j := fun b hb => by
                rw [Finset.mem_range]
                by_contra hge
                push Not at hge
                by_cases hbj : b = j
                · exact hnot (hbj ▸ hb)
                · exact hnot (hdown j b (by omega) hb)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_range] at hc
              omega
          set t_end : ℝ := t_lo + (m : ℝ) * h_t
          have hmN : m ≤ N := by
            have h1 := Finset.card_filter_le (Finset.range N)
              (fun j => t_lo + ((j + 1 : ℕ) : ℝ) * h_t ≤ v / (2 + δ₁))
            simpa only [m, J, Finset.card_range] using h1
          have hη₁_pos : 0 < η₁ := by simp only [η₁]; linarith only [hη]
          have htlo1 : 1 ≤ t_lo := by simp only [t_lo]; linarith only [hδ₁_pos]
          have hsum_nn : 0 ≤ (∑ j ∈ J, ∑ ℓ ∈ Lbin j, (phiRough (z ^ v / (ℓ : ℝ)) ((ℓ : ℝ) - 1) : ℝ)) /
              (z ^ v / Real.log z) :=
            div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
              (div_pos (Real.rpow_pos_of_pos hz_pos v) hlogz_pos).le
          have hm_bound : m = 0 ∨ t_end ≤ v / (2 + δ₁) := by
            by_cases hm0 : m = 0
            · exact Or.inl hm0
            · right
              have hm_mem : m - 1 ∈ J := by rw [hJ_eq_range, Finset.mem_range]; omega
              simp only [J, Finset.mem_filter] at hm_mem
              have h1 : m - 1 + 1 = m := by omega
              simpa only [t_end, h1] using hm_mem.2
          have hsum_bins :
              ∑ j ∈ Finset.range m,
                ((∫ t in (t_lo + (j : ℝ) * h_t)..(t_lo + ((j + 1 : ℕ) : ℝ) * h_t),
                    cW.W (v / t - 1) / t ^ 2) -
                  3 * η₁ * (1 / (t_lo + (j : ℝ) * h_t) - 1 / (t_lo + ((j + 1 : ℕ) : ℝ) * h_t)) -
                  η₁ / (N : ℝ)) ≤
                (∑ j ∈ J, ∑ ℓ ∈ Lbin j, (phiRough (z ^ v / (ℓ : ℝ)) ((ℓ : ℝ) - 1) : ℝ)) /
                  (z ^ v / Real.log z) := by
            have h1 := Finset.sum_le_sum hJ_int
            rw [hJ_eq_range] at h1
            exact h1.trans (by rw [← hJ_eq_range]; exact hJ_sum)
          have hsum_J_comb :
              (∫ t in t_lo..t_end, cW.W (v / t - 1) / t ^ 2) - 4 * η₁ ≤
                (∑ j ∈ J, ∑ ℓ ∈ Lbin j, (phiRough (z ^ v / (ℓ : ℝ)) ((ℓ : ℝ) - 1) : ℝ)) /
                  (z ^ v / Real.log z) :=
            rough_ind_glue_sum cW hv2 hv5 hδ₁_pos hh_t_pos hη₁_pos htlo1 hmN hN_pos hsum_nn hm_bound hsum_bins
          have hδB : 4 * B_W * δ₁ ≤ η₁ := by
            have h1 : δ₁ ≤ η / (100 * B_W) := (min_le_left _ _).trans (min_le_left _ _)
            have h2 : δ₁ * (100 * B_W) ≤ η := (le_div_iff₀ (by positivity)).mp h1
            simp only [η₁]; nlinarith only [h2, hη, hBW_pos, hδ₁_pos]
          have h5htB : 5 * B_W * h_t ≤ 3 * η₁ := by
            simp only [η₁]; linarith only [hBW_ht, hη]
          have hcase_W : (v / (2 + δ₁) ≤ t_lo ∧ t_end = t_lo) ∨
              (t_lo ≤ t_end ∧ t_end ≤ v / (2 + δ₁) ∧ v / (2 + δ₁) ≤ t_end + h_t) := by
            by_cases hv_small : v / (2 + δ₁) ≤ t_lo
            · left
              have hm0 : m = 0 := by
                by_contra hne
                have h0_mem : 0 ∈ J := by rw [hJ_eq_range, Finset.mem_range]; omega
                simp only [J, Finset.mem_filter] at h0_mem
                have h1 : t_lo + h_t ≤ v / (2 + δ₁) := by
                  have h' := h0_mem.2
                  norm_num at h'
                  linarith only [h']
                linarith only [h1, hv_small, hh_t_pos]
              exact ⟨hv_small, by rw [show t_end = t_lo + (m : ℝ) * h_t from rfl, hm0]; norm_num⟩
            · push Not at hv_small
              right
              have ht_end_ge : t_lo ≤ t_end :=
                le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hh_t_pos.le)
              have ht_end_le_v2 : t_end ≤ v / (2 + δ₁) := by
                rcases hm_bound with hm0 | hle
                · rw [show t_end = t_lo + (m : ℝ) * h_t from rfl, hm0]; norm_num; exact hv_small.le
                · exact hle
              have ht_end_ub : v / (2 + δ₁) ≤ t_end + h_t := by
                by_cases hmN_eq : m = N
                · have hte_hi : t_end = t_hi := by
                    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
                    simp only [t_end, hmN_eq, h_t]; field_simp [hNpos.ne']; ring
                  have hv_le_hi : v / (2 + δ₁) ≤ t_hi := by
                    simp only [t_hi]
                    calc v / (2 + δ₁) ≤ v / 2 := div_le_div_of_nonneg_left (by linarith only [hv2]) (by norm_num) (by linarith only [hδ₁_pos])
                      _ ≤ ((k' + 1 : ℕ) : ℝ) / 2 := div_le_div_of_nonneg_right hv.2 (by norm_num)
                  linarith only [hte_hi, hv_le_hi, hh_t_pos]
                · have hm_lt : m < N := lt_of_le_of_ne hmN hmN_eq
                  have hm_not : m ∉ J := by rw [hJ_eq_range, Finset.mem_range]; omega
                  simp only [J, Finset.mem_filter, Finset.mem_range, not_and] at hm_not
                  have hgt := lt_of_not_ge (hm_not hm_lt)
                  simp only [t_end]; push_cast at hgt ⊢; linarith only [hgt]
              exact ⟨ht_end_ge, ht_end_le_v2, ht_end_ub⟩
          have hint_to_W :
              (1 / v) * (∫ r in (1 : ℝ)..(v - 1), cW.W r) - 4 * η₁ ≤
                ∫ t in t_lo..t_end, cW.W (v / t - 1) / t ^ 2 :=
            rough_ind_int_to_W cW hv2 hv5 hδ₁_pos (min_le_right _ _) hh_t_pos hη₁_pos hBW_pos
              rfl hW_le hδB h5htB hcase_W
          have hpr := h_pr z hz_pr v ⟨hv.1, hv5⟩
          have hden_pos : 0 < z ^ v / Real.log z := div_pos (Real.rpow_pos_of_pos hz_pos v) hlogz_pos
          have htot_div := div_le_div_of_nonneg_right hsum_le hden_pos.le
          rw [add_div] at htot_div
          have hW_int := cW.W_int_le v ⟨hv2, hv5⟩
          have hW_div : cW.W v ≤ 1 / v + (1 / v) * ∫ r in (1 : ℝ)..(v - 1), cW.W r := by
            have h1 := div_le_div_of_nonneg_right hW_int (by linarith only [hv2] : (0 : ℝ) ≤ v)
            rw [mul_div_cancel_left₀ _ (by linarith only [hv2] : v ≠ 0), add_div] at h1
            have hEq : (∫ r in (1 : ℝ)..(v - 1), cW.W r) / v = (1 / v) * ∫ r in (1 : ℝ)..(v - 1), cW.W r := by ring
            linarith only [h1, hEq]
          unfold roughDens
          simp only [η₁] at hpr hsum_J_comb hint_to_W ⊢
          linarith only [htot_div, hpr, hsum_J_comb, hint_to_W, hW_div, hη]
  exact hstep 5 (by omega) le_rfl δ₀ hδ₀ hδ₀4 ε hε

noncomputable def roughInd (y : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ) then 1 else 0

lemma sum_roughInd_eq_phiRough (y x : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, roughInd y k = (phiRough x y : ℝ) := by
  unfold phiRough roughInd
  rw [Finset.card_filter, Nat.cast_sum]
  have hsub : Finset.Icc 2 ⌊x⌋₊ ⊆ Finset.Icc 0 ⌊x⌋₊ := Finset.Icc_subset_Icc_left (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    split_ifs <;> simp_all
  · intro k hk hnot
    simp only [Finset.mem_Icc] at hk hnot
    have hk2 : ¬ 2 ≤ k := by omega
    simp [hk2]

theorem sum_inv_rough_ge (cW : RoughCert) {a b ε : ℝ}
    (ha : 1 < a) (hab : a < b) (hb5 : b ≤ 5) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      (∫ v in a..b, cW.W v) - ε ≤
        ∑ n ∈ (Finset.Ioc ⌊y ^ a⌋₊ ⌊y ^ b⌋₊).filter
          (fun n => ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ)), (1 : ℝ) / (n : ℝ) := by
  set δ₀ : ℝ := min ((a - 1) / 2) (1 / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
  have hδ₀4 : δ₀ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have h1δ_le_a : 1 + δ₀ ≤ a := by linarith [min_le_left ((a - 1) / 2) (1 / 8)]
  obtain ⟨Y₁, hY₁2, hrough⟩ := rough_uniform_lower cW hδ₀_pos hδ₀4 (show 0 < ε / (2 * (b - a)) by positivity)
  obtain ⟨Y₂, hY₂2, hsmall⟩ := phiRough_div_eventually_small (show 0 < ε / 2 by positivity)
  refine ⟨max (max Y₁ Y₂) 4, (by norm_num : (2 : ℝ) ≤ 4).trans (le_max_right _ _), fun y hy => ?_⟩
  have hy1 : Y₁ ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hy)
  have hy2 : Y₂ ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hy)
  have hy4 : 4 ≤ y := (le_max_right _ _).trans hy
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hya_pos : 0 < y ^ a := Real.rpow_pos_of_pos hy_pos a
  have hya_le_yb : y ^ a ≤ y ^ b := Real.rpow_le_rpow_of_exponent_le (by linarith) hab.le
  have hderiv_inv : ∀ t ∈ Set.Icc (y ^ a) (y ^ b), HasDerivAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) t :=
    fun t ht => hasDerivAt_inv (hya_pos.trans_le ht.1).ne'
  have hderiv_eq : ∀ t ∈ Set.Icc (y ^ a) (y ^ b), deriv (fun u : ℝ => u⁻¹) t = -(t ^ 2)⁻¹ :=
    fun t ht => (hderiv_inv t ht).deriv
  have hcont_f' : ContinuousOn (deriv (fun u : ℝ => u⁻¹)) (Set.Icc (y ^ a) (y ^ b)) :=
    (((continuousOn_pow 2 : ContinuousOn (fun t : ℝ => t ^ 2) (Set.Icc (y ^ a) (y ^ b))).inv₀
      fun t ht => pow_ne_zero 2 (hya_pos.trans_le ht.1).ne').neg).congr hderiv_eq
  have habel := sum_mul_eq_sub_sub_integral_mul (roughInd y) hya_pos.le hya_le_yb
    (fun t ht => (hderiv_inv t ht).differentiableAt) hcont_f'.integrableOn_Icc
  have hya4 : 4 ≤ y ^ a := by
    calc (4 : ℝ) ≤ y := hy4
      _ = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha.le
  have hlhs_eq :
      ∑ n ∈ (Finset.Ioc ⌊y ^ a⌋₊ ⌊y ^ b⌋₊).filter
        (fun n => ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ)), (1 : ℝ) / (n : ℝ) =
      ∑ k ∈ Finset.Ioc ⌊y ^ a⌋₊ ⌊y ^ b⌋₊, (k : ℝ)⁻¹ * roughInd y k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ioc] at hk
    have hk2 : 2 ≤ k := by
      have h4 : 4 ≤ ⌊y ^ a⌋₊ := Nat.le_floor hya4
      omega
    unfold roughInd
    simp [hk2, one_div]
  rw [hlhs_eq, habel]
  simp_rw [sum_roughInd_eq_phiRough]
  rw [← intervalIntegral.integral_of_le hya_le_yb]
  have htop_nn : 0 ≤ (y ^ b)⁻¹ * (phiRough (y ^ b) y : ℝ) := by positivity
  have hbot_le : (y ^ a)⁻¹ * (phiRough (y ^ a) y : ℝ) ≤ ε / 2 := by
    rw [inv_mul_eq_div]
    exact hsmall y hy2 (y ^ a) (by
      calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ ≤ y ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha.le)
  have hint_pos :
      (∫ v in a..b, (cW.W v - ε / (2 * (b - a)))) ≤
        -(∫ t in (y ^ a)..(y ^ b), deriv (fun u : ℝ => u⁻¹) t * (phiRough t y : ℝ)) := by
    rw [← intervalIntegral.integral_neg]
    have hcongr1 :
        ∫ t in (y ^ a)..(y ^ b), -(deriv (fun u : ℝ => u⁻¹) t * (phiRough t y : ℝ)) =
        ∫ t in (y ^ a)..(y ^ b), (phiRough t y : ℝ) / t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hya_le_yb] at ht
      rw [hderiv_eq t ht]; ring
    rw [hcongr1]
    have hsub :
        ∫ v in a..b, (cW.W v - ε / (2 * (b - a))) =
        ∫ t in (y ^ a)..(y ^ b),
          ((cW.W (Real.log t / Real.log y) - ε / (2 * (b - a))) / (t * Real.log y)) := by
      have h1 := intervalIntegral.integral_comp_mul_deriv'
        (f := fun t => Real.log t / Real.log y)
        (f' := fun t => (t * Real.log y)⁻¹)
        (g := fun v => cW.W v - ε / (2 * (b - a)))
        (a := y ^ a) (b := y ^ b)
        (fun t ht => by
          rw [Set.uIcc_of_le hya_le_yb] at ht
          have htp : 0 < t := hya_pos.trans_le ht.1
          have hd := (Real.hasDerivAt_log htp.ne').div_const (Real.log y)
          convert hd using 1
          rw [mul_inv_rev, div_eq_mul_inv, mul_comm])
        ((continuousOn_id.mul continuousOn_const : ContinuousOn (fun t : ℝ => t * Real.log y) (Set.uIcc (y ^ a) (y ^ b))).inv₀ fun t ht => by
          rw [Set.uIcc_of_le hya_le_yb] at ht
          exact mul_ne_zero (hya_pos.trans_le ht.1).ne' hlogy_pos.ne')
        ((cW.W_cont.sub continuousOn_const).mono fun v hv => by
          rcases hv with ⟨t, ht, rfl⟩
          rw [Set.uIcc_of_le hya_le_yb] at ht
          have htp : 0 < t := hya_pos.trans_le ht.1
          have hva : a ≤ Real.log t / Real.log y := by
            rw [le_div_iff₀ hlogy_pos, ← Real.log_rpow hy_pos]
            exact Real.log_le_log hya_pos ht.1
          have hvb : Real.log t / Real.log y ≤ b := by
            rw [div_le_iff₀ hlogy_pos, ← Real.log_rpow hy_pos]
            exact Real.log_le_log htp ht.2
          exact ⟨by linarith, hvb.trans hb5⟩)
      have hlo : Real.log (y ^ a) / Real.log y = a := by rw [Real.log_rpow hy_pos]; field_simp
      have hhi : Real.log (y ^ b) / Real.log y = b := by rw [Real.log_rpow hy_pos]; field_simp
      rw [hlo, hhi] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t _ => by
        simp only [Function.comp_apply, div_eq_mul_inv]
    rw [hsub]
    have hcont_lo : ContinuousOn
        (fun t => (cW.W (Real.log t / Real.log y) - ε / (2 * (b - a))) / (t * Real.log y))
        (Set.Icc (y ^ a) (y ^ b)) := by
      refine ((cW.W_cont.comp (((Real.continuousOn_log.mono (t := Set.Icc (y ^ a) (y ^ b))
        (fun (t : ℝ) ht => (hya_pos.trans_le ht.1).ne')).div_const _))
        fun t ht => by
          have htp : 0 < t := hya_pos.trans_le ht.1
          have hva : a ≤ Real.log t / Real.log y := by
            rw [le_div_iff₀ hlogy_pos, ← Real.log_rpow hy_pos]; exact Real.log_le_log hya_pos ht.1
          have hvb : Real.log t / Real.log y ≤ b := by
            rw [div_le_iff₀ hlogy_pos, ← Real.log_rpow hy_pos]; exact Real.log_le_log htp ht.2
          exact ⟨by linarith, hvb.trans hb5⟩).sub continuousOn_const).div
        (continuousOn_id.mul continuousOn_const)
        fun t ht => mul_ne_zero (hya_pos.trans_le ht.1).ne' hlogy_pos.ne'
    have hphi_ii : IntervalIntegrable (fun t => (phiRough t y : ℝ) / t ^ 2) volume (y ^ a) (y ^ b) := by
      have h1 := integrableOn_mul_sum_Icc (m := 0) (roughInd y) hya_pos.le hcont_f'.integrableOn_Icc
      have h1n : IntegrableOn (fun t => -(deriv (fun u : ℝ => u⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, roughInd y k))
          (Set.Icc (y ^ a) (y ^ b)) := h1.neg
      have h2 : IntegrableOn (fun t => -(deriv (fun u : ℝ => u⁻¹) t * (phiRough t y : ℝ)))
          (Set.Icc (y ^ a) (y ^ b)) := by
        simpa only [sum_roughInd_eq_phiRough] using h1n
      exact ii_of_icc hya_le_yb (h2.congr_fun (fun t ht => by dsimp only; rw [hderiv_eq t ht]; ring) measurableSet_Icc)
    refine intervalIntegral.integral_mono_on hya_le_yb
      (ii_of_icc hya_le_yb hcont_lo.integrableOn_Icc) hphi_ii fun t ht => ?_
    have htp : 0 < t := hya_pos.trans_le ht.1
    set v := Real.log t / Real.log y
    have hva : a ≤ v := by
      rw [show v = Real.log t / Real.log y from rfl, le_div_iff₀ hlogy_pos, ← Real.log_rpow hy_pos]
      exact Real.log_le_log hya_pos ht.1
    have hvb : v ≤ b := by
      rw [show v = Real.log t / Real.log y from rfl, div_le_iff₀ hlogy_pos, ← Real.log_rpow hy_pos]
      exact Real.log_le_log htp ht.2
    have hpow_t : y ^ v = t := by
      rw [Real.rpow_def_of_pos hy_pos]
      have h1 : Real.log y * v = Real.log t := by simp only [v]; field_simp
      rw [h1, Real.exp_log htp]
    have hrg := hrough y hy1 v ⟨h1δ_le_a.trans hva, hvb.trans hb5⟩
    unfold roughDens at hrg
    rw [hpow_t] at hrg
    have hmul := (le_div_iff₀ (div_pos htp hlogy_pos)).mp hrg
    rw [div_le_div_iff₀ (mul_pos htp hlogy_pos) (sq_pos_of_pos htp)]
    have hEq : (cW.W v - ε / (2 * (b - a))) * (t / Real.log y) * (t * Real.log y) =
        (cW.W v - ε / (2 * (b - a))) * t ^ 2 := by field_simp
    have h1 : (cW.W v - ε / (2 * (b - a))) * t ^ 2 ≤ (phiRough t y : ℝ) * (t * Real.log y) := by
      have := mul_le_mul_of_nonneg_right hmul (mul_pos htp hlogy_pos).le
      linarith
    exact h1
  have hint_sub : ∫ v in a..b, (cW.W v - ε / (2 * (b - a))) = (∫ v in a..b, cW.W v) - ε / 2 := by
    rw [intervalIntegral.integral_sub
      (cont_ii cW.W_cont (by linarith) hb5 hab.le)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp
  linarith

private lemma band_coprime_elem_lb (cR : SmoothCert)
    {y z x u θ η δ₁ s₀ ε_s bi0 bi1 : ℝ}
    (hθ0 : 0 < θ) (hy4 : 4 ≤ y) (hz_eq : z = y ^ θ) (hz2 : 2 ≤ z)
    (hxlo : y ^ (u - η) ≤ x) (hxhi : x ≤ y ^ u)
    (hη_pos : 0 < η) (hs₀_le : s₀ ≤ η / (2 * θ)) (hη_le : η ≤ δ₁ / 2) (hbi1_le : bi1 ≤ u - δ₁)
    (hεs_pos : 0 < ε_s)
    (hsmooth : ∀ s ∈ Set.Icc s₀ 9, cR.R s - ε_s ≤ smoothDens z s)
    {n : ℕ} (hn_lo : ⌊y ^ bi0⌋₊ < n) (hn_hi : n ≤ ⌊y ^ bi1⌋₊) :
    max 0 (cR.R ((u - bi0) / θ) - ε_s) * (x / (n : ℝ)) ≤ (psiSmooth (x / (n : ℝ)) z : ℝ) := by
  have hy_pos : 0 < y := by linarith only [hy4]
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith only [hy4])
  have hz_pos : 0 < z := by linarith only [hz2]
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith only [hz2])
  have hx_pos : 0 < x := (Real.rpow_pos_of_pos hy_pos _).trans_le hxlo
  have hn_gt : y ^ bi0 < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hn_lo
  have hn_le : (n : ℝ) ≤ y ^ bi1 := (Nat.cast_le.mpr hn_hi).trans (Nat.floor_le (by positivity))
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.rpow_pos_of_pos hy_pos bi0).trans hn_gt
  have hxn_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
  set sn : ℝ := Real.log (x / (n : ℝ)) / Real.log z
  have hpow_xn : z ^ sn = x / (n : ℝ) := by
    rw [Real.rpow_def_of_pos hz_pos]
    have h1 : Real.log z * sn = Real.log (x / (n : ℝ)) := by simp only [sn]; field_simp [hlogz_pos.ne']
    rw [h1, Real.exp_log hxn_pos]
  have hsn_lo : (u - η - bi1) / θ ≤ sn := by
    simp only [sn, hz_eq]
    rw [Real.log_rpow hy_pos, Real.log_div hx_pos.ne' hn_pos.ne',
        div_le_div_iff₀ hθ0 (mul_pos hθ0 hlogy_pos)]
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hy_pos _) hxlo
    have h2 := Real.log_le_log hn_pos hn_le
    rw [Real.log_rpow hy_pos] at h1 h2
    nlinarith only [h1, h2, hθ0, hlogy_pos]
  have hsn_hi : sn ≤ (u - bi0) / θ := by
    simp only [sn, hz_eq]
    rw [Real.log_rpow hy_pos, Real.log_div hx_pos.ne' hn_pos.ne',
        div_le_div_iff₀ (mul_pos hθ0 hlogy_pos) hθ0]
    have h1 := Real.log_le_log hx_pos hxhi
    have h2 := Real.log_lt_log (Real.rpow_pos_of_pos hy_pos _) hn_gt
    rw [Real.log_rpow hy_pos] at h1 h2
    nlinarith only [h1, h2, hθ0, hlogy_pos]
  by_cases hsn9 : 9 ≤ sn
  · have hu9 : 9 ≤ (u - bi0) / θ := hsn9.trans hsn_hi
    rw [cR.R_zero_of_ge _ hu9, zero_sub, max_eq_left (by linarith only [hεs_pos]), zero_mul]
    exact Nat.cast_nonneg _
  · have hsn_ge_s₀ : s₀ ≤ sn := by
      have h1 : η / (2 * θ) ≤ (u - η - bi1) / θ := by
        rw [div_le_div_iff₀ (by positivity) hθ0]
        nlinarith only [hη_pos, hη_le, hbi1_le, hθ0]
      exact hs₀_le.trans (h1.trans hsn_lo)
    have hsm := hsmooth sn ⟨hsn_ge_s₀, le_of_not_ge hsn9⟩
    unfold smoothDens at hsm
    rw [hpow_xn] at hsm
    have hsn_nn : 0 ≤ sn := by
      have h1 : 0 ≤ (u - η - bi1) / θ := div_nonneg (by linarith only [hη_pos, hη_le, hbi1_le]) hθ0.le
      exact h1.trans hsn_lo
    have hR_mono : cR.R ((u - bi0) / θ) ≤ cR.R sn :=
      cR.R_anti (Set.mem_Ici.mpr hsn_nn) (Set.mem_Ici.mpr (hsn_nn.trans hsn_hi)) hsn_hi
    have hge : cR.R ((u - bi0) / θ) - ε_s ≤ (psiSmooth (x / (n : ℝ)) z : ℝ) / (x / (n : ℝ)) := by
      linarith only [hsm, hR_mono]
    by_cases hpos_r : 0 ≤ cR.R ((u - bi0) / θ) - ε_s
    · rw [max_eq_right hpos_r]
      exact (le_div_iff₀ hxn_pos).mp hge
    · rw [max_eq_left (le_of_not_ge hpos_r), zero_mul]
      exact Nat.cast_nonneg _

private lemma band_coprime_bin_int (cR : SmoothCert) (cW : RoughCert)
    {u θ h_b B_W ε_s ε₁ bi0 bi1 : ℝ} {N : ℕ}
    (hθ0 : 0 < θ) (hh_b_pos : 0 < h_b) (hεs_pos : 0 < ε_s) (hε₁_pos : 0 < ε₁) (hN_pos : 0 < N)
    (hbi0_ge1 : 1 ≤ bi0) (hbi01 : bi0 ≤ bi1) (hbi_step : bi1 - bi0 ≤ h_b)
    (hbi1_le_u : bi1 ≤ u) (hbi1_le5 : bi1 ≤ 5)
    (hW_le : ∀ v ∈ Set.Icc (1 : ℝ) 5, cW.W v ≤ B_W) :
    (∫ v in bi0..bi1, cR.R ((u - v) / θ) * cW.W v) -
      (cR.lipConst / θ) * B_W * h_b ^ 2 - ε_s * (∫ v in bi0..bi1, cW.W v) - ε₁ / (N : ℝ) ≤
      max 0 (cR.R ((u - bi0) / θ) - ε_s) * ((∫ v in bi0..bi1, cW.W v) - ε₁ / (N : ℝ)) := by
  have hW_int_nn : 0 ≤ ∫ v in bi0..bi1, cW.W v :=
    intervalIntegral.integral_nonneg hbi01 fun v hv => cW.W_nonneg v ⟨hbi0_ge1.trans hv.1, hv.2.trans hbi1_le5⟩
  have hW_int_le : ∫ v in bi0..bi1, cW.W v ≤ B_W * h_b := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hbi01
      (cont_ii cW.W_cont hbi0_ge1 hbi1_le5 hbi01)
      (intervalIntegrable_const (c := B_W)) fun v hv => hW_le v ⟨hbi0_ge1.trans hv.1, hv.2.trans hbi1_le5⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hBW_nn : 0 ≤ B_W := (cW.W_nonneg bi0 ⟨hbi0_ge1, hbi01.trans hbi1_le5⟩).trans (hW_le bi0 ⟨hbi0_ge1, hbi01.trans hbi1_le5⟩)
    nlinarith only [hmono, hbi_step, hBW_nn]
  have hRW_ub : ∫ v in bi0..bi1, cR.R ((u - v) / θ) * cW.W v ≤
      (cR.R ((u - bi0) / θ) + (cR.lipConst / θ) * h_b) * ∫ v in bi0..bi1, cW.W v := by
    rw [← intervalIntegral.integral_const_mul]
    have hcont_lhs : ContinuousOn (fun v => cR.R ((u - v) / θ) * cW.W v) (Set.Icc bi0 bi1) :=
      (cR.R_cont.comp ((continuous_const.sub continuous_id).div_const _)).continuousOn.mul
        (cW.W_cont.mono (t := Set.Icc bi0 bi1) fun (v : ℝ) hv => ⟨hbi0_ge1.trans hv.1, hv.2.trans hbi1_le5⟩)
    refine intervalIntegral.integral_mono_on hbi01
      (ii_of_icc hbi01 hcont_lhs.integrableOn_Icc)
      (ii_of_icc hbi01 (continuousOn_const.mul (cW.W_cont.mono (t := Set.Icc bi0 bi1) fun (v : ℝ) hv =>
        ⟨hbi0_ge1.trans hv.1, hv.2.trans hbi1_le5⟩)).integrableOn_Icc)
      fun v hv => by
        have huv0 : 0 ≤ (u - v) / θ := div_nonneg (by linarith only [hbi1_le_u, hv.2]) hθ0.le
        have hub0 : 0 ≤ (u - bi0) / θ := div_nonneg (by linarith only [hbi1_le_u, hbi01]) hθ0.le
        have hlip := cR.R_lip ((u - v) / θ) ((u - bi0) / θ) huv0 hub0
        have habs : |(u - v) / θ - (u - bi0) / θ| ≤ h_b / θ := by
          have hEq : (u - v) / θ - (u - bi0) / θ = -(v - bi0) / θ := by ring
          rw [hEq, abs_div, abs_neg, abs_of_nonneg (sub_nonneg.mpr hv.1), abs_of_pos hθ0]
          exact div_le_div_of_nonneg_right (by linarith only [hv.2, hbi_step]) hθ0.le
        have hR_le : cR.R ((u - v) / θ) ≤ cR.R ((u - bi0) / θ) + (cR.lipConst / θ) * h_b := by
          have h1 := (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left habs cR.lipConst_nonneg))
          have hEq : cR.lipConst * (h_b / θ) = (cR.lipConst / θ) * h_b := by ring
          linarith only [h1, hEq]
        exact mul_le_mul_of_nonneg_right hR_le (cW.W_nonneg v ⟨hbi0_ge1.trans hv.1, hv.2.trans hbi1_le5⟩)
  have hR_le1 : max 0 (cR.R ((u - bi0) / θ) - ε_s) ≤ 1 := by
    refine max_le (by norm_num) ?_
    have hub0 : 0 ≤ (u - bi0) / θ := div_nonneg (by linarith only [hbi1_le_u, hbi01]) hθ0.le
    have h1 : cR.R ((u - bi0) / θ) ≤ 1 := by
      by_cases hge1 : 1 ≤ (u - bi0) / θ
      · exact (cR.R_anti (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr hub0) hge1).trans
          (cR.R_le_one 1 ⟨by norm_num, le_rfl⟩)
      · exact cR.R_le_one _ ⟨hub0, le_of_not_ge hge1⟩
    linarith only [h1, hεs_pos]
  have hge_max : cR.R ((u - bi0) / θ) - ε_s ≤ max 0 (cR.R ((u - bi0) / θ) - ε_s) := le_max_right _ _
  have hlip_h2 : (cR.lipConst / θ) * h_b * ∫ v in bi0..bi1, cW.W v ≤ (cR.lipConst / θ) * B_W * h_b ^ 2 := by
    have hnn : 0 ≤ (cR.lipConst / θ) * h_b := mul_nonneg (div_nonneg cR.lipConst_nonneg hθ0.le) hh_b_pos.le
    have h1 := mul_le_mul_of_nonneg_left hW_int_le hnn
    linarith only [h1]
  have hεN_nn : 0 ≤ ε₁ / (N : ℝ) := by positivity
  nlinarith only [hRW_ub, hR_le1, hge_max, hlip_h2, hW_int_nn, hεN_nn]

private lemma band_coprime_glue_and_tails (cR : SmoothCert) (cW : RoughCert)
    {u θ δ₁ B_W ε₁ ε_s a_b b_b h_b : ℝ} {N : ℕ}
    (hu5 : u ≤ 5) (hθ0 : 0 < θ) (hδ₁_pos : 0 < δ₁)
    (hBW_pos : 0 < B_W) (hε₁_pos : 0 < ε₁) (hεs_pos : 0 < ε_s)
    (hN_pos : 0 < N) (hab_b : a_b < b_b) (hh_b_pos : 0 < h_b)
    (ha_eq : a_b = 1 + δ₁) (hb_eq : b_b = u - δ₁) (hh_eq : h_b = (b_b - a_b) / (N : ℝ))
    (hW_le : ∀ v ∈ Set.Icc (1 : ℝ) 5, cW.W v ≤ B_W)
    (hδB : δ₁ * B_W ≤ ε₁)
    (hN_err : (N : ℝ) * ((cR.lipConst / θ) * B_W * h_b ^ 2) ≤ ε₁)
    (hεs_le : ε_s * (B_W * (u - 1)) ≤ ε₁) :
    (∫ v in (1 : ℝ)..u, cR.R ((u - v) / θ) * cW.W v) - 5 * ε₁ ≤
      ∑ i ∈ Finset.range N,
        ((∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b),
            cR.R ((u - v) / θ) * cW.W v) -
          (cR.lipConst / θ) * B_W * h_b ^ 2 -
          ε_s * (∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b), cW.W v) -
          ε₁ / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have h1_le_a : (1 : ℝ) ≤ a_b := by linarith only [ha_eq, hδ₁_pos]
  have hb_le_u : b_b ≤ u := by linarith only [hb_eq, hδ₁_pos]
  have ha_le_u : a_b ≤ u := hab_b.le.trans hb_le_u
  have h1_le_b : (1 : ℝ) ≤ b_b := h1_le_a.trans hab_b.le
  have hNh : (N : ℝ) * h_b = b_b - a_b := by rw [hh_eq]; field_simp [hNpos.ne']
  have hbb_eq : a_b + (N : ℝ) * h_b = b_b := by linarith only [hNh]
  have hcont_RW : ContinuousOn (fun v : ℝ => cR.R ((u - v) / θ) * cW.W v) (Set.Icc 1 u) :=
    (cR.R_cont.comp ((continuous_const.sub continuous_id).div_const _)).continuousOn.mul
      (cW.W_cont.mono (t := Set.Icc (1 : ℝ) u) fun (v : ℝ) hv => ⟨hv.1, hv.2.trans hu5⟩)
  have hsplit_RW : ∀ r : ℕ, r ≤ N →
      ∫ v in a_b..(a_b + (r : ℝ) * h_b), cR.R ((u - v) / θ) * cW.W v =
        ∑ i ∈ Finset.range r,
          ∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b),
            cR.R ((u - v) / θ) * cW.W v := by
    intro r hr
    induction r with
    | zero => simp
    | succ q ihq =>
      rw [Finset.sum_range_succ, ← ihq (by omega)]
      have hq1 : a_b ≤ a_b + (q : ℝ) * h_b := le_add_of_nonneg_right (by positivity)
      have hq2 : a_b + (q : ℝ) * h_b ≤ a_b + ((q + 1 : ℕ) : ℝ) * h_b := by
        push_cast; linarith only [hh_b_pos]
      have hq3 : a_b + ((q + 1 : ℕ) : ℝ) * h_b ≤ b_b := by
        have hqr : ((q + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr
        have hmul := mul_le_mul_of_nonneg_right hqr hh_b_pos.le
        linarith only [hmul, hNh]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (cont_ii hcont_RW h1_le_a ((hq2.trans hq3).trans hb_le_u) hq1)
        (cont_ii hcont_RW (h1_le_a.trans hq1) (hq3.trans hb_le_u) hq2)).symm
  have hsplit_W : ∀ r : ℕ, r ≤ N →
      ∫ v in a_b..(a_b + (r : ℝ) * h_b), cW.W v =
        ∑ i ∈ Finset.range r,
          ∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b), cW.W v := by
    intro r hr
    induction r with
    | zero => simp
    | succ q ihq =>
      rw [Finset.sum_range_succ, ← ihq (by omega)]
      have hq1 : a_b ≤ a_b + (q : ℝ) * h_b := le_add_of_nonneg_right (by positivity)
      have hq2 : a_b + (q : ℝ) * h_b ≤ a_b + ((q + 1 : ℕ) : ℝ) * h_b := by
        push_cast; linarith only [hh_b_pos]
      have hq3 : a_b + ((q + 1 : ℕ) : ℝ) * h_b ≤ b_b := by
        have hqr : ((q + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr
        have hmul := mul_le_mul_of_nonneg_right hqr hh_b_pos.le
        linarith only [hmul, hNh]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (cont_ii cW.W_cont h1_le_a (((hq2.trans hq3).trans hb_le_u).trans hu5) hq1)
        (cont_ii cW.W_cont (h1_le_a.trans hq1) ((hq3.trans hb_le_u).trans hu5) hq2)).symm
  have hSRW := hsplit_RW N le_rfl; rw [hbb_eq] at hSRW
  have hSW := hsplit_W N le_rfl; rw [hbb_eq] at hSW
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hSRW, ← Finset.mul_sum, ← hSW]
  have herr2 : ε_s * ∫ v in a_b..b_b, cW.W v ≤ ε₁ := by
    have hWab : ∫ v in a_b..b_b, cW.W v ≤ B_W * (u - 1) := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hab_b.le
        (cont_ii cW.W_cont h1_le_a (hb_le_u.trans hu5) hab_b.le)
        (intervalIntegrable_const (c := B_W))
        fun v hv => hW_le v ⟨h1_le_a.trans hv.1, (hv.2.trans hb_le_u).trans hu5⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hba : b_b - a_b ≤ u - 1 := by linarith only [ha_eq, hb_eq, hδ₁_pos]
      nlinarith only [hmono, hba, hBW_pos]
    exact (mul_le_mul_of_nonneg_left hWab hεs_pos.le).trans hεs_le
  have herr3 : (N : ℝ) * (ε₁ / (N : ℝ)) = ε₁ := by field_simp [hNpos.ne']
  have hRW_le_BW : ∀ v ∈ Set.Icc (1 : ℝ) u, cR.R ((u - v) / θ) * cW.W v ≤ B_W := by
    intro v hv
    have huv0 : 0 ≤ (u - v) / θ := div_nonneg (sub_nonneg.mpr hv.2) hθ0.le
    have hR1 : cR.R ((u - v) / θ) ≤ 1 := by
      by_cases h1 : 1 ≤ (u - v) / θ
      · exact (cR.R_anti (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr huv0) h1).trans
          (cR.R_le_one 1 ⟨by norm_num, le_rfl⟩)
      · exact cR.R_le_one _ ⟨huv0, le_of_not_ge h1⟩
    have hW1 := hW_le v ⟨hv.1, hv.2.trans hu5⟩
    have hW0 := cW.W_nonneg v ⟨hv.1, hv.2.trans hu5⟩
    nlinarith only [hR1, hW1, hW0]
  have hstrip1 : ∫ v in (1 : ℝ)..a_b, cR.R ((u - v) / θ) * cW.W v ≤ ε₁ := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) h1_le_a
      (cont_ii hcont_RW le_rfl ha_le_u h1_le_a)
      (intervalIntegrable_const (c := B_W))
      fun v hv => hRW_le_BW v ⟨hv.1, hv.2.trans ha_le_u⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hEq : (a_b - 1) * B_W = δ₁ * B_W := by rw [ha_eq]; ring
    linarith only [hmono, hEq, hδB]
  have hstrip2 : ∫ v in b_b..u, cR.R ((u - v) / θ) * cW.W v ≤ ε₁ := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hb_le_u
      (cont_ii hcont_RW h1_le_b le_rfl hb_le_u)
      (intervalIntegrable_const (c := B_W))
      fun v hv => hRW_le_BW v ⟨h1_le_b.trans hv.1, hv.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hEq : (u - b_b) * B_W = δ₁ * B_W := by rw [hb_eq]; ring
    linarith only [hmono, hEq, hδB]
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (1 : ℝ)) (b := a_b) (c := b_b)
    (cont_ii hcont_RW le_rfl ha_le_u h1_le_a)
    (cont_ii hcont_RW h1_le_a hb_le_u hab_b.le)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (1 : ℝ)) (b := b_b) (c := u)
    (cont_ii hcont_RW le_rfl hb_le_u h1_le_b)
    (cont_ii hcont_RW h1_le_b le_rfl hb_le_u)
  linarith only [hsp1, hsp2, hstrip1, hstrip2, hN_err, herr2, herr3]

private lemma band_coprime_term1 (cR : SmoothCert)
    {y z x u θ η s₀ ε₁ ε_s : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hy4 : 4 ≤ y) (hz_eq : z = y ^ θ) (hz2 : 2 ≤ z)
    (hxlo : y ^ (u - η) ≤ x) (hxhi : x ≤ y ^ u)
    (hη_lt : η < u - 1) (hs₀_pos : 0 < s₀) (hs₀_half : s₀ ≤ 1 / 2)
    (hε₁_pos : 0 < ε₁) (hεs_le : ε_s ≤ ε₁)
    (hsmooth : ∀ s ∈ Set.Icc s₀ 9, cR.R s - ε_s ≤ smoothDens z s) :
    cR.R (u / θ) - ε₁ ≤ (psiSmooth x z : ℝ) / x := by
  have hy_pos : 0 < y := by linarith only [hy4]
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith only [hy4])
  have hz_pos : 0 < z := by linarith only [hz2]
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith only [hz2])
  have hx_pos : 0 < x := (Real.rpow_pos_of_pos hy_pos _).trans_le hxlo
  set sx : ℝ := Real.log x / Real.log z
  have hpow_x : z ^ sx = x := by
    rw [Real.rpow_def_of_pos hz_pos]
    have h1 : Real.log z * sx = Real.log x := by simp only [sx]; field_simp [hlogz_pos.ne']
    rw [h1, Real.exp_log hx_pos]
  have hsx_lo : (u - η) / θ ≤ sx := by
    simp only [sx, hz_eq]
    rw [Real.log_rpow hy_pos, div_le_div_iff₀ hθ0 (mul_pos hθ0 hlogy_pos)]
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hy_pos _) hxlo
    rw [Real.log_rpow hy_pos] at h1
    nlinarith only [h1, hθ0, hlogy_pos]
  have hsx_hi : sx ≤ u / θ := by
    simp only [sx, hz_eq]
    rw [Real.log_rpow hy_pos, div_le_div_iff₀ (mul_pos hθ0 hlogy_pos) hθ0]
    have h1 := Real.log_le_log hx_pos hxhi
    rw [Real.log_rpow hy_pos] at h1
    nlinarith only [h1, hθ0, hlogy_pos]
  by_cases hsx9 : 9 ≤ sx
  · have hu9 : 9 ≤ u / θ := hsx9.trans hsx_hi
    rw [cR.R_zero_of_ge (u / θ) hu9]
    have hnn : 0 ≤ (psiSmooth x z : ℝ) / x := div_nonneg (Nat.cast_nonneg _) hx_pos.le
    linarith only [hnn, hε₁_pos]
  · have hsx_ge_s₀ : s₀ ≤ sx := by
      have h2 : 1 ≤ (u - η) / θ := by rw [one_le_div hθ0]; linarith only [hθ1, hη_lt]
      linarith only [hs₀_half, h2, hsx_lo]
    have hsm := hsmooth sx ⟨hsx_ge_s₀, le_of_not_ge hsx9⟩
    unfold smoothDens at hsm
    rw [hpow_x] at hsm
    have hR_mono : cR.R (u / θ) ≤ cR.R sx :=
      cR.R_anti (Set.mem_Ici.mpr (by linarith only [hsx_ge_s₀, hs₀_pos]))
        (Set.mem_Ici.mpr (by linarith only [hsx_ge_s₀, hs₀_pos, hsx_hi])) hsx_hi
    linarith only [hsm, hR_mono, hεs_le]

private lemma band_coprime_bins_pack
    {y x u η δ₁ a_b b_b h_b : ℝ} {N : ℕ}
    (hy4 : 4 ≤ y) (hxlo : y ^ (u - η) ≤ x) (hδ₁_pos : 0 < δ₁) (hη_le : η ≤ δ₁ / 2)
    (hh_b_pos : 0 < h_b) (hN_pos : 0 < N)
    (ha_eq : a_b = 1 + δ₁) (hb_eq : b_b = u - δ₁) (hh_eq : h_b = (b_b - a_b) / (N : ℝ)) :
    let Nbin : ℕ → Finset ℕ := fun i =>
      (Finset.Ioc ⌊y ^ (a_b + (i : ℝ) * h_b)⌋₊
        ⌊y ^ (a_b + ((i + 1 : ℕ) : ℝ) * h_b)⌋₊).filter
        (fun n => ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ))
    (Finset.range N).biUnion Nbin ⊆
        (Finset.Icc 2 ⌊x⌋₊).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ)) ∧
      Set.PairwiseDisjoint (Finset.range N : Set ℕ) Nbin := by
  intro Nbin
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hNh : (N : ℝ) * h_b = b_b - a_b := by rw [hh_eq]; field_simp [hNpos.ne']
  constructor
  · intro n hn
    simp only [Finset.mem_biUnion, Finset.mem_range, Nbin, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨i, hi, ⟨hlo, hhi⟩, hrough⟩
    have hge2 : 2 ≤ n := by
      have hy_le : 2 ≤ y ^ (a_b + (i : ℝ) * h_b) := by
        calc (2 : ℝ) ≤ y := by linarith only [hy4]
          _ = y ^ (1 : ℝ) := (Real.rpow_one y).symm
          _ ≤ y ^ (a_b + (i : ℝ) * h_b) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hy4])
            (by linarith only [ha_eq, hδ₁_pos, show 0 ≤ (i : ℝ) * h_b by positivity])
      have hfl2 : 2 ≤ ⌊y ^ (a_b + (i : ℝ) * h_b)⌋₊ := Nat.le_floor (by norm_num; exact hy_le)
      omega
    have hle_x : n ≤ ⌊x⌋₊ := by
      have hiN : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
      have hmul : ((i + 1 : ℕ) : ℝ) * h_b ≤ (N : ℝ) * h_b := mul_le_mul_of_nonneg_right hiN hh_b_pos.le
      have hexp : a_b + ((i + 1 : ℕ) : ℝ) * h_b ≤ u - η := by
        linarith only [hmul, hNh, hb_eq, hη_le, hδ₁_pos]
      have hy_le_x' : y ^ (a_b + ((i + 1 : ℕ) : ℝ) * h_b) ≤ x :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hy4]) hexp).trans hxlo
      exact hhi.trans (Nat.floor_mono hy_le_x')
    exact ⟨⟨hge2, hle_x⟩, hrough⟩
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro n hni hnj
    simp only [Nbin, Finset.mem_filter, Finset.mem_Ioc] at hni hnj
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have hijR : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
      have hexp : a_b + ((i + 1 : ℕ) : ℝ) * h_b ≤ a_b + (j : ℝ) * h_b :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hijR hh_b_pos.le)
      have hle : ⌊y ^ (a_b + ((i + 1 : ℕ) : ℝ) * h_b)⌋₊ ≤ ⌊y ^ (a_b + (j : ℝ) * h_b)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hy4]) hexp)
      omega
    · have hjiR : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlt
      have hexp : a_b + ((j + 1 : ℕ) : ℝ) * h_b ≤ a_b + (i : ℝ) * h_b :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hjiR hh_b_pos.le)
      have hle : ⌊y ^ (a_b + ((j + 1 : ℕ) : ℝ) * h_b)⌋₊ ≤ ⌊y ^ (a_b + (i : ℝ) * h_b)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hy4]) hexp)
      omega

theorem band_coprime_uniform_lower (cR : SmoothCert) (cW : RoughCert)
    {θ u ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu1 : 1 < u) (hu5 : u ≤ 5) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∃ η : ℝ, 0 < η ∧ η < u - 1 ∧
      ∀ y : ℝ, Y₀ ≤ y → ∀ x : ℝ, y ^ (u - η) ≤ x → x ≤ y ^ u →
        θ * (certBandG cR cW u θ - ε) ≤
          (coprimeCountUpTo (bandProd ⌊y ^ θ⌋₊ ⌊y⌋₊) ⌊x⌋₊ : ℝ) / x := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn cW.W_cont
  set B_W : ℝ := max B₀ 1
  have hBW_pos : 0 < B_W := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hW_le : ∀ v ∈ Set.Icc (1 : ℝ) 5, cW.W v ≤ B_W := fun v hv => by
    have h1 := hB₀ v hv; rw [Real.norm_eq_abs] at h1
    exact ((le_abs_self _).trans h1).trans (le_max_left _ _)
  set ε₁ : ℝ := θ * ε / 8
  have hε₁_pos : 0 < ε₁ := by positivity
  set δ₁ : ℝ := min (min ((u - 1) / 4) (ε₁ / (4 * B_W))) (1 / 8)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
  have hL1_pos : 0 < cR.lipConst + 1 := by linarith [cR.lipConst_nonneg]
  set η : ℝ := min (min (δ₁ / 2) (θ * ε₁ / (4 * (cR.lipConst + 1) * B_W))) ((u - 1) / 4)
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hη_lt : η < u - 1 := (min_le_right _ _).trans_lt (by linarith)
  set a_b : ℝ := 1 + δ₁
  set b_b : ℝ := u - δ₁
  have hab_b : a_b < b_b := by
    have : δ₁ ≤ (u - 1) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    simp only [a_b, b_b]; linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max ((cR.lipConst + 1) * B_W * (b_b - a_b) ^ 2 / (θ * ε₁) * 4) 4)
  have hN_pos : 0 < N := by
    have : (4 : ℝ) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
    exact_mod_cast (by linarith : (0 : ℝ) < (N : ℝ))
  set h_b : ℝ := (b_b - a_b) / (N : ℝ)
  have hh_b_pos : 0 < h_b := div_pos (sub_pos.mpr hab_b) (by positivity)
  set s₀ : ℝ := min (η / (2 * θ)) (1 / 2)
  have hs₀_pos : 0 < s₀ := lt_min (by positivity) (by norm_num)
  have hs₀1 : s₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set ε_s : ℝ := ε₁ / (4 * B_W * (u - 1) + 2)
  have hεs_pos : 0 < ε_s := by positivity
  obtain ⟨Z_s, hZs2, hsmooth⟩ := smooth_uniform_lower cR hs₀_pos hs₀1 hεs_pos
  have hbin_rough : ∀ i ∈ Finset.range N,
      ∃ Yi : ℝ, 2 ≤ Yi ∧ ∀ y : ℝ, Yi ≤ y →
        (∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b), cW.W v) - ε₁ / (N : ℝ) ≤
          ∑ n ∈ (Finset.Ioc ⌊y ^ (a_b + (i : ℝ) * h_b)⌋₊
              ⌊y ^ (a_b + ((i + 1 : ℕ) : ℝ) * h_b)⌋₊).filter
            (fun n => ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ)), (1 : ℝ) / (n : ℝ) := by
    intro i hi
    have ha_i : 1 < a_b + (i : ℝ) * h_b := by simp only [a_b]; nlinarith
    have hab_i : a_b + (i : ℝ) * h_b < a_b + ((i + 1 : ℕ) : ℝ) * h_b := by push_cast; linarith
    have hb_i : a_b + ((i + 1 : ℕ) : ℝ) * h_b ≤ 5 := by
      have hiN : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi)
      have hNh : (N : ℝ) * h_b = b_b - a_b := by simp only [h_b]; field_simp
      have : a_b + ((i + 1 : ℕ) : ℝ) * h_b ≤ b_b := by nlinarith
      simp only [b_b] at this; linarith
    exact sum_inv_rough_ge cW ha_i hab_i hb_i (by positivity)
  have hY_bins : ∃ Yb : ℝ, 2 ≤ Yb ∧ ∀ i ∈ Finset.range N, ∀ y : ℝ, Yb ≤ y →
      (∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b), cW.W v) - ε₁ / (N : ℝ) ≤
        ∑ n ∈ (Finset.Ioc ⌊y ^ (a_b + (i : ℝ) * h_b)⌋₊
            ⌊y ^ (a_b + ((i + 1 : ℕ) : ℝ) * h_b)⌋₊).filter
          (fun n => ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ)), (1 : ℝ) / (n : ℝ) := by
    choose Yf hYf2 hYf using hbin_rough
    refine ⟨max ((Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN_pos⟩
        (fun i => if hi : i ∈ Finset.range N then Yf i hi else 2)) 2, le_max_right _ _,
      fun i hi y hy => hYf i hi y ?_⟩
    have hle := Finset.le_sup' (f := fun j => if hj : j ∈ Finset.range N then Yf j hj else 2) hi
    rw [dite_eq_left hi] at hle
    exact (hle.trans (le_max_left _ _)).trans hy
  obtain ⟨Y_bins, hYb2, hYb⟩ := hY_bins
  set Y_s : ℝ := Real.exp (Real.log Z_s / θ)
  refine ⟨max (max Y_bins Y_s) 4, (by norm_num : (2 : ℝ) ≤ 4).trans (le_max_right _ _),
    η, hη_pos, hη_lt, fun y hy x hxlo hxhi => ?_⟩
  have hy_b : Y_bins ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hy)
  have hy_s : Y_s ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hy)
  have hy4 : 4 ≤ y := (le_max_right _ _).trans hy
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  set z : ℝ := y ^ θ
  have hz_ge_Zs : Z_s ≤ z := by
    have hlog := Real.log_le_log (Real.exp_pos _) hy_s
    rw [Real.log_exp, div_le_iff₀ hθ0] at hlog
    have hZpos : 0 < Z_s := by linarith
    calc Z_s = Real.exp (Real.log Z_s) := (Real.exp_log hZpos).symm
      _ ≤ Real.exp (θ * Real.log y) := Real.exp_le_exp.mpr (by linarith)
      _ = y ^ θ := by rw [Real.rpow_def_of_pos hy_pos, mul_comm]
  have hz2 : 2 ≤ z := hZs2.trans hz_ge_Zs
  have hz_pos : 0 < z := by linarith
  have hz_le_y : z ≤ y := by
    calc y ^ θ ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1.le
      _ = y := Real.rpow_one y
  have hy_le_x : y ≤ x := by
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ (u - η) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ x := hxlo
  have hx_pos : 0 < x := hy_pos.trans_le hy_le_x
  have hfact := coprimeCountUpTo_ge_smooth_add_sum (by linarith : 1 ≤ z) hz_le_y hy_le_x
  let Nbin : ℕ → Finset ℕ := fun i =>
    (Finset.Ioc ⌊y ^ (a_b + (i : ℝ) * h_b)⌋₊
      ⌊y ^ (a_b + ((i + 1 : ℕ) : ℝ) * h_b)⌋₊).filter
      (fun n => ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ))
  have ⟨hsub_N, hdisj_N⟩ := band_coprime_bins_pack hy4 hxlo hδ₁_pos
    ((min_le_left _ _).trans (min_le_left _ _)) hh_b_pos hN_pos rfl rfl rfl
  have hεs_le_ε₁ : ε_s ≤ ε₁ := div_le_self hε₁_pos.le (by
    have h0 : 0 ≤ 4 * B_W * (u - 1) := by positivity
    linarith only [h0])
  have hterm1 : cR.R (u / θ) - ε₁ ≤ (psiSmooth x z : ℝ) / x :=
    band_coprime_term1 cR hθ0 hθ1 hy4 rfl hz2 hxlo hxhi hη_lt hs₀_pos (min_le_right _ _)
      hε₁_pos hεs_le_ε₁ (hsmooth z hz_ge_Zs)
  have hbin_term : ∀ i ∈ Finset.range N,
      max 0 (cR.R ((u - (a_b + (i : ℝ) * h_b)) / θ) - ε_s) *
        ((∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b), cW.W v) - ε₁ / (N : ℝ)) ≤
      (∑ n ∈ Nbin i, (psiSmooth (x / (n : ℝ)) z : ℝ)) / x := by
    intro i hi
    set bi0 := a_b + (i : ℝ) * h_b
    set bi1 := a_b + ((i + 1 : ℕ) : ℝ) * h_b
    have hbi1_le : bi1 ≤ b_b := by
      have hiN : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi)
      have hNh : (N : ℝ) * h_b = b_b - a_b := by simp only [h_b]; field_simp
      simp only [bi1]; nlinarith
    have hn_lb : ∀ n ∈ Nbin i,
        max 0 (cR.R ((u - bi0) / θ) - ε_s) * (x / (n : ℝ)) ≤ (psiSmooth (x / (n : ℝ)) z : ℝ) := by
      intro n hn
      simp only [Nbin, Finset.mem_filter, Finset.mem_Ioc] at hn
      exact band_coprime_elem_lb cR hθ0 hy4 rfl hz2 hxlo hxhi hη_pos (min_le_left _ _)
        ((min_le_left _ _).trans (min_le_left _ _)) hbi1_le hεs_pos
        (hsmooth z hz_ge_Zs) hn.1.1 hn.1.2
    have hsum_n := Finset.sum_le_sum hn_lb
    rw [← Finset.mul_sum] at hsum_n
    have hdiv := div_le_div_of_nonneg_right hsum_n hx_pos.le
    have hsimp : max 0 (cR.R ((u - bi0) / θ) - ε_s) * (∑ n ∈ Nbin i, x / (n : ℝ)) / x =
        max 0 (cR.R ((u - bi0) / θ) - ε_s) * (∑ n ∈ Nbin i, (1 : ℝ) / (n : ℝ)) := by
      have h1 : ∑ n ∈ Nbin i, x / (n : ℝ) = x * ∑ n ∈ Nbin i, (1 : ℝ) / (n : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [h1]; field_simp
    rw [hsimp] at hdiv
    exact (mul_le_mul_of_nonneg_left (hYb i hi y hy_b) (le_max_left _ _)).trans hdiv
  have hsum_N := Finset.sum_le_sum hbin_term
  rw [← Finset.sum_div] at hsum_N
  have hbin_int : ∀ i ∈ Finset.range N,
      (∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b),
          cR.R ((u - v) / θ) * cW.W v) -
        (cR.lipConst / θ) * B_W * h_b ^ 2 - ε_s * (∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b), cW.W v) -
        ε₁ / (N : ℝ) ≤
      max 0 (cR.R ((u - (a_b + (i : ℝ) * h_b)) / θ) - ε_s) *
        ((∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b), cW.W v) - ε₁ / (N : ℝ)) := by
    intro i hi
    set bi0 := a_b + (i : ℝ) * h_b
    set bi1 := a_b + ((i + 1 : ℕ) : ℝ) * h_b
    have hbi_eq : bi1 - bi0 = h_b := by simp only [bi0, bi1]; push_cast; ring
    have hbi1_le : bi1 ≤ b_b := by
      have hiN : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi)
      have hNh : (N : ℝ) * h_b = b_b - a_b := by simp only [h_b]; field_simp
      have hmul : ((i + 1 : ℕ) : ℝ) * h_b ≤ (N : ℝ) * h_b := mul_le_mul_of_nonneg_right hiN hh_b_pos.le
      simp only [bi1]; linarith only [hmul, hNh]
    have hbi0_ge1 : 1 ≤ bi0 := by
      have h1 : (1 : ℝ) ≤ a_b := by simp only [a_b]; linarith only [hδ₁_pos]
      linarith only [h1, show 0 ≤ (i : ℝ) * h_b by positivity]
    have hbi1_le_u : bi1 ≤ u := by simp only [b_b] at hbi1_le; linarith only [hbi1_le, hδ₁_pos]
    exact band_coprime_bin_int cR cW hθ0 hh_b_pos hεs_pos hε₁_pos hN_pos
      hbi0_ge1 (by linarith only [hbi_eq, hh_b_pos]) (by linarith only [hbi_eq])
      hbi1_le_u (hbi1_le_u.trans hu5) hW_le
  have hsum_int := Finset.sum_le_sum hbin_int
  have herr_tot : (∫ v in (1 : ℝ)..u, cR.R ((u - v) / θ) * cW.W v) - 5 * ε₁ ≤
      ∑ i ∈ Finset.range N,
        ((∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b),
            cR.R ((u - v) / θ) * cW.W v) -
          (cR.lipConst / θ) * B_W * h_b ^ 2 -
          ε_s * (∫ v in (a_b + (i : ℝ) * h_b)..(a_b + ((i + 1 : ℕ) : ℝ) * h_b), cW.W v) -
          ε₁ / (N : ℝ)) := by
    have hδB : δ₁ * B_W ≤ ε₁ := by
      have h1 : δ₁ ≤ ε₁ / (4 * B_W) := (min_le_left _ _).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 4 * B_W)).mp h1
      linarith only [h2, hε₁_pos]
    have hN_err : (N : ℝ) * ((cR.lipConst / θ) * B_W * h_b ^ 2) ≤ ε₁ := by
      have h1 : (cR.lipConst + 1) * B_W * (b_b - a_b) ^ 2 / (θ * ε₁) * 4 < (N : ℝ) :=
        (le_max_left _ _).trans_lt hN_gt
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hEq : (N : ℝ) * ((cR.lipConst / θ) * B_W * h_b ^ 2) =
          cR.lipConst * B_W * (b_b - a_b) ^ 2 / (θ * (N : ℝ)) := by
        simp only [h_b]; field_simp [hNpos.ne', hθ0.ne']
      rw [hEq, div_le_iff₀ (by positivity)]
      have h2 : (cR.lipConst + 1) * B_W * (b_b - a_b) ^ 2 * 4 < θ * ε₁ * (N : ℝ) := by
        have h' := (div_lt_iff₀ (by positivity : 0 < θ * ε₁)).mp
          (by linarith only [h1] : (cR.lipConst + 1) * B_W * (b_b - a_b) ^ 2 / (θ * ε₁) < (N : ℝ) / 4)
        linarith only [h']
      have h3 : cR.lipConst * B_W * (b_b - a_b) ^ 2 ≤ (cR.lipConst + 1) * B_W * (b_b - a_b) ^ 2 := by
        have hsq : 0 ≤ B_W * (b_b - a_b) ^ 2 := by positivity
        linarith only [hsq]
      have hpos : 0 ≤ (cR.lipConst + 1) * B_W * (b_b - a_b) ^ 2 := by positivity
      have hcomm : ε₁ * (θ * (N : ℝ)) = θ * ε₁ * (N : ℝ) := by ring
      linarith only [h2, h3, hpos, hcomm]
    have hεs_le : ε_s * (B_W * (u - 1)) ≤ ε₁ := by
      simp only [ε_s]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hε₁_pos, show 0 ≤ B_W * (u - 1) by positivity]
    exact band_coprime_glue_and_tails cR cW hu5 hθ0 hδ₁_pos hBW_pos hε₁_pos hεs_pos
      hN_pos hab_b hh_b_pos rfl rfl rfl hW_le hδB hN_err hεs_le
  have htot_nat : psiSmooth x z + ∑ i ∈ Finset.range N, ∑ n ∈ Nbin i, psiSmooth (x / (n : ℝ)) z ≤
      coprimeCountUpTo (bandProd ⌊z⌋₊ ⌊y⌋₊) ⌊x⌋₊ := by
    rw [← Finset.sum_biUnion hdisj_N]
    exact (Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub_N) _).trans hfact
  have htot_div : (psiSmooth x z : ℝ) / x +
      (∑ i ∈ Finset.range N, ∑ n ∈ Nbin i, (psiSmooth (x / (n : ℝ)) z : ℝ)) / x ≤
      (coprimeCountUpTo (bandProd ⌊z⌋₊ ⌊y⌋₊) ⌊x⌋₊ : ℝ) / x := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hx_pos.le
    exact_mod_cast htot_nat
  unfold certBandG
  have hG_mul : θ * ((cR.R (u / θ) + ∫ v in (1 : ℝ)..u, cR.R ((u - v) / θ) * cW.W v) / θ - ε) =
      cR.R (u / θ) + (∫ v in (1 : ℝ)..u, cR.R ((u - v) / θ) * cW.W v) - 8 * ε₁ := by
    simp only [ε₁]; field_simp [hθ0.ne']
  rw [hG_mul]
  linarith only [htot_div, hterm1, hsum_N, hsum_int, herr_tot, hε₁_pos]

end GranvilleLumley
