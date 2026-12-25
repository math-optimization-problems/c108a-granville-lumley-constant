module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Basic


public section

open MeasureTheory

namespace GranvilleLumley

structure SmoothCert where
  R : ℝ → ℝ
  R_cont : Continuous R
  R_nonneg : ∀ s : ℝ, 0 ≤ R s
  R_anti : AntitoneOn R (Set.Ici 0)
  R_le_one : ∀ s ∈ Set.Icc (0 : ℝ) 1, R s ≤ 1
  R_zero_of_ge : ∀ s : ℝ, 9 ≤ s → R s = 0
  lipConst : ℝ
  lipConst_nonneg : 0 ≤ lipConst
  R_lip : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |R s - R t| ≤ lipConst * |s - t|
  R_int_le : ∀ s : ℝ, 1 ≤ s → s * R s ≤ ∫ t in (s - 1)..s, R t

structure RoughCert where
  W : ℝ → ℝ
  W_cont : ContinuousOn W (Set.Icc 1 5)
  W_nonneg : ∀ v ∈ Set.Icc (1 : ℝ) 5, 0 ≤ W v
  W_le_inv : ∀ v ∈ Set.Icc (1 : ℝ) 2, v * W v ≤ 1
  W_int_le : ∀ v ∈ Set.Icc (2 : ℝ) 5, v * W v ≤ 1 + ∫ r in (1 : ℝ)..(v - 1), W r

@[expose] noncomputable def certBandG (cR : SmoothCert) (cW : RoughCert) (u θ : ℝ) : ℝ :=
  (cR.R (u / θ) + ∫ v in (1 : ℝ)..u, cR.R ((u - v) / θ) * cW.W v) / θ

end GranvilleLumley
