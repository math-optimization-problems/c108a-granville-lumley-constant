module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

namespace GranvilleLumley

@[expose] def coprimeCountUpTo (Q m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun k : ℕ => Nat.Coprime k Q)).card

@[expose] def shiftedPosCount (N X L : ℕ) : ℕ :=
  ((Finset.Icc 1 L).filter (fun t : ℕ => Nat.Coprime (X + t) N)).card

def twoShiftCenter {Q₁ Q₂ Q₃ : ℕ}
    (h12 : Q₁.Coprime Q₂) (h13 : Q₁.Coprime Q₃) (h23 : Q₂.Coprime Q₃)
    (_L h r : ℕ) : ℕ :=
  let a2 : ℕ := (Q₂ - h % Q₂) % Q₂
  let x12 := Nat.chineseRemainder h12 0 a2
  let h12_3 : (Q₁ * Q₂).Coprime Q₃ := h13.mul_left h23
  (Nat.chineseRemainder h12_3 x12.1 r).1

lemma twoShiftCenter_mod_Q1 {Q₁ Q₂ Q₃ : ℕ}
    (h12 : Q₁.Coprime Q₂) (h13 : Q₁.Coprime Q₃) (h23 : Q₂.Coprime Q₃)
    (L h r : ℕ) :
    twoShiftCenter h12 h13 h23 L h r ≡ 0 [MOD Q₁] := by
  unfold twoShiftCenter
  set a2 : ℕ := (Q₂ - h % Q₂) % Q₂
  set x12 := Nat.chineseRemainder h12 0 a2
  set h12_3 : (Q₁ * Q₂).Coprime Q₃ := h13.mul_left h23
  have hmod12 : (Nat.chineseRemainder h12_3 x12.1 r).1 ≡ x12.1 [MOD Q₁ * Q₂] :=
    (Nat.chineseRemainder h12_3 x12.1 r).2.1
  exact (hmod12.of_dvd (dvd_mul_right Q₁ Q₂)).trans x12.2.1

lemma twoShiftCenter_add_h_mod_Q2 {Q₁ Q₂ Q₃ : ℕ} (hQ₂ : 0 < Q₂)
    (h12 : Q₁.Coprime Q₂) (h13 : Q₁.Coprime Q₃) (h23 : Q₂.Coprime Q₃)
    (L h r : ℕ) :
    twoShiftCenter h12 h13 h23 L h r + h ≡ 0 [MOD Q₂] := by
  unfold twoShiftCenter
  set a2 : ℕ := (Q₂ - h % Q₂) % Q₂
  set x12 := Nat.chineseRemainder h12 0 a2
  set h12_3 : (Q₁ * Q₂).Coprime Q₃ := h13.mul_left h23
  have hmod12 : (Nat.chineseRemainder h12_3 x12.1 r).1 ≡ x12.1 [MOD Q₁ * Q₂] :=
    (Nat.chineseRemainder h12_3 x12.1 r).2.1
  have hmod2 : (Nat.chineseRemainder h12_3 x12.1 r).1 ≡ a2 [MOD Q₂] :=
    (hmod12.of_dvd (dvd_mul_left Q₂ Q₁)).trans x12.2.2
  have hadd := hmod2.add_right h
  refine hadd.trans ?_
  rw [Nat.ModEq]
  have hlt : h % Q₂ < Q₂ := Nat.mod_lt h hQ₂
  have h1 : (a2 + h) % Q₂ = ((Q₂ - h % Q₂) + h % Q₂) % Q₂ := by
    simp only [a2, Nat.add_mod, Nat.mod_mod]
  rw [h1, Nat.sub_add_cancel hlt.le, Nat.mod_self, Nat.zero_mod]

lemma twoShiftCenter_mod_Q3 {Q₁ Q₂ Q₃ : ℕ}
    (h12 : Q₁.Coprime Q₂) (h13 : Q₁.Coprime Q₃) (h23 : Q₂.Coprime Q₃)
    (L h r : ℕ) :
    twoShiftCenter h12 h13 h23 L h r ≡ r [MOD Q₃] := by
  unfold twoShiftCenter
  exact (Nat.chineseRemainder (h13.mul_left h23) _ r).2.2

lemma modEq_coprime_iff {a b m : ℕ} (h : a ≡ b [MOD m]) :
    Nat.Coprime a m ↔ Nat.Coprime b m := by
  simp only [Nat.coprime_iff_gcd_eq_one, h.gcd_eq]

lemma coprime_add_iff_dist {Q₂ X h t : ℕ} (hmod : X + h ≡ 0 [MOD Q₂]) :
    Nat.Coprime (X + t) Q₂ ↔ Nat.Coprime (if h ≤ t then t - h else h - t) Q₂ := by
  split_ifs with hlt
  · have hEq : X + t ≡ t - h [MOD Q₂] := by
      have h1 : X + t = (X + h) + (t - h) := by omega
      rw [h1]
      simpa using hmod.add_right (t - h)
    exact modEq_coprime_iff hEq
  · have hlt' : t ≤ h := Nat.le_of_not_ge hlt
    have h1 : (X + t) + (h - t) = X + h := by omega
    have hsum : (X + t) + (h - t) ≡ 0 [MOD Q₂] := by rwa [h1]
    constructor
    · intro hcop
      have hcop_sym : Nat.Coprime Q₂ (h - t) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hdvd : Nat.gcd Q₂ (h - t) ∣ (X + t) := by
          have hg1 : Nat.gcd Q₂ (h - t) ∣ Q₂ := Nat.gcd_dvd_left _ _
          have hg2 : Nat.gcd Q₂ (h - t) ∣ (h - t) := Nat.gcd_dvd_right _ _
          have hQ2_dvd : Q₂ ∣ (X + t) + (h - t) := Nat.dvd_of_mod_eq_zero hsum
          exact (Nat.dvd_add_left hg2).mp (hg1.trans hQ2_dvd)
        have hdvd_gcd : Nat.gcd Q₂ (h - t) ∣ Nat.gcd (X + t) Q₂ :=
          Nat.dvd_gcd hdvd (Nat.gcd_dvd_left _ _)
        rw [hcop.gcd_eq_one] at hdvd_gcd
        exact Nat.eq_one_of_dvd_one hdvd_gcd
      exact hcop_sym.symm
    · intro hcop
      have hcop_sym : Nat.Coprime Q₂ (X + t) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hdvd : Nat.gcd Q₂ (X + t) ∣ (h - t) := by
          have hg1 : Nat.gcd Q₂ (X + t) ∣ Q₂ := Nat.gcd_dvd_left _ _
          have hg2 : Nat.gcd Q₂ (X + t) ∣ (X + t) := Nat.gcd_dvd_right _ _
          have hQ2_dvd : Q₂ ∣ (X + t) + (h - t) := Nat.dvd_of_mod_eq_zero hsum
          exact (Nat.dvd_add_right hg2).mp (hg1.trans hQ2_dvd)
        have hdvd_gcd : Nat.gcd Q₂ (X + t) ∣ Nat.gcd (h - t) Q₂ :=
          Nat.dvd_gcd hdvd (Nat.gcd_dvd_left _ _)
        rw [hcop.gcd_eq_one] at hdvd_gcd
        exact Nat.eq_one_of_dvd_one hdvd_gcd
      exact hcop_sym.symm

lemma card_filter_coprime_add_range (Q₃ t : ℕ) (hQ₃ : 0 < Q₃) :
    ((Finset.range Q₃).filter (fun r => Nat.Coprime (r + t) Q₃)).card = Nat.totient Q₃ := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun r _ => (r + t) % Q₃) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ hQ₃, ?_⟩
    exact ((modEq_coprime_iff (Nat.mod_modEq (r + t) Q₃)).mpr hr.2).symm
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have hmod : r₁ + t ≡ r₂ + t [MOD Q₃] := heq
    have hmod' : r₁ ≡ r₂ [MOD Q₃] := Nat.ModEq.add_right_cancel' t hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hmod'
    exact hmod'
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨(b + (Q₃ - t % Q₃)) % Q₃, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hQ₃, ?_⟩
      have hsum : ((b + (Q₃ - t % Q₃)) % Q₃ + t) % Q₃ = b := by
        have hlt : t % Q₃ < Q₃ := Nat.mod_lt t hQ₃
        calc ((b + (Q₃ - t % Q₃)) % Q₃ + t) % Q₃
            = (b + (Q₃ - t % Q₃) + t % Q₃) % Q₃ := by
                simp only [Nat.add_mod, Nat.mod_mod]
          _ = (b + Q₃) % Q₃ := by rw [Nat.add_assoc, Nat.sub_add_cancel hlt.le]
          _ = b % Q₃ := Nat.add_mod_right b Q₃
          _ = b := Nat.mod_eq_of_lt hb.1
      have hmod : (b + (Q₃ - t % Q₃)) % Q₃ + t ≡ b [MOD Q₃] := by
        rw [Nat.ModEq, hsum, Nat.mod_eq_of_lt hb.1]
      exact (modEq_coprime_iff hmod).mpr hb.2.symm
    · have hlt : t % Q₃ < Q₃ := Nat.mod_lt t hQ₃
      calc ((b + (Q₃ - t % Q₃)) % Q₃ + t) % Q₃
          = (b + (Q₃ - t % Q₃) + t % Q₃) % Q₃ := by
              simp only [Nat.add_mod, Nat.mod_mod]
        _ = (b + Q₃) % Q₃ := by rw [Nat.add_assoc, Nat.sub_add_cancel hlt.le]
        _ = b % Q₃ := Nat.add_mod_right b Q₃
        _ = b := Nat.mod_eq_of_lt hb.1

lemma card_filter_dist_coprime {Q₂ L t : ℕ} (hQ₂ : 1 < Q₂) (ht1 : 1 ≤ t) (htL : t ≤ L) :
    ((Finset.Icc 0 L).filter (fun h => Nat.Coprime (if h ≤ t then t - h else h - t) Q₂)).card =
      coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t) := by
  have hsplit : Finset.Icc 0 L = (Finset.Ico 0 t ∪ {t}) ∪ Finset.Ioc t L := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
      Finset.mem_Ioc]
    omega
  rw [hsplit, Finset.filter_union, Finset.filter_union]
  have hdisj1 : Disjoint ((Finset.Ico 0 t).filter (fun h => Nat.Coprime (if h ≤ t then t - h else h - t) Q₂))
      (({t} : Finset ℕ).filter (fun h => Nat.Coprime (if h ≤ t then t - h else h - t) Q₂)) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at h1 h2
    omega
  have hdisj2 : Disjoint
      (((Finset.Ico 0 t).filter (fun h => Nat.Coprime (if h ≤ t then t - h else h - t) Q₂)) ∪
        (({t} : Finset ℕ).filter (fun h => Nat.Coprime (if h ≤ t then t - h else h - t) Q₂)))
      ((Finset.Ioc t L).filter (fun h => Nat.Coprime (if h ≤ t then t - h else h - t) Q₂)) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton,
      Finset.mem_Ioc] at h1 h2
    omega
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hmid : (({t} : Finset ℕ).filter (fun h => Nat.Coprime (if h ≤ t then t - h else h - t) Q₂)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h hh
    simp only [Finset.mem_singleton] at hh
    subst hh
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.coprime_zero_left]
    omega
  rw [hmid, add_zero]
  congr 1
  · unfold coprimeCountUpTo
    refine Finset.card_bij (fun h _ => t - h) ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hh ⊢
      have hle : h ≤ t := hh.1.2.le
      simp only [hle, ↓reduceIte] at hh
      exact ⟨⟨by omega, by omega⟩, hh.2⟩
    · intro h₁ hh₁ h₂ hh₂ heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hh₁ hh₂
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨t - k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
      simp only [show t - k ≤ t by omega, ↓reduceIte]
      have hsub : t - (t - k) = k := by omega
      rw [hsub]
      exact hk.2
  · unfold coprimeCountUpTo
    refine Finset.card_bij (fun h _ => h - t) ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hh ⊢
      have hnotle : ¬ h ≤ t := Nat.not_le.mpr hh.1.1
      simp only [hnotle, ↓reduceIte] at hh
      exact ⟨⟨by omega, by omega⟩, hh.2⟩
    · intro h₁ hh₁ h₂ hh₂ heq
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hh₁ hh₂
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨t + k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simp only [show ¬ t + k ≤ t by omega, ↓reduceIte]
      have hsub : t + k - t = k := by omega
      rw [hsub]
      exact hk.2

theorem twoShift_exact_sum {Q₁ Q₂ Q₃ L : ℕ}
    (hQ₂ : 1 < Q₂) (hQ₃ : 0 < Q₃)
    (h12 : Q₁.Coprime Q₂) (h13 : Q₁.Coprime Q₃) (h23 : Q₂.Coprime Q₃) :
    ∑ h ∈ Finset.Icc 0 L, ∑ r ∈ Finset.range Q₃,
        shiftedPosCount (Q₁ * Q₂ * Q₃) (twoShiftCenter h12 h13 h23 L h r) L =
      Nat.totient Q₃ *
        ∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t Q₁),
          (coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t)) := by
  have hQ₂_pos : 0 < Q₂ := by omega
  have h_ind : ∀ h r,
      shiftedPosCount (Q₁ * Q₂ * Q₃) (twoShiftCenter h12 h13 h23 L h r) L =
        ∑ t ∈ Finset.Icc 1 L,
          if Nat.Coprime t Q₁ ∧
             Nat.Coprime (if h ≤ t then t - h else h - t) Q₂ ∧
             Nat.Coprime (r + t) Q₃
          then 1 else 0 := by
    intro h r
    unfold shiftedPosCount
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcop_iff :
        Nat.Coprime (twoShiftCenter h12 h13 h23 L h r + t) (Q₁ * Q₂ * Q₃) ↔
          Nat.Coprime t Q₁ ∧
          Nat.Coprime (if h ≤ t then t - h else h - t) Q₂ ∧
          Nat.Coprime (r + t) Q₃ := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      have hc1 : Nat.Coprime (twoShiftCenter h12 h13 h23 L h r + t) Q₁ ↔ Nat.Coprime t Q₁ := by
        have hm := (twoShiftCenter_mod_Q1 h12 h13 h23 L h r).add_right t
        simpa using modEq_coprime_iff hm
      have hc2 : Nat.Coprime (twoShiftCenter h12 h13 h23 L h r + t) Q₂ ↔
          Nat.Coprime (if h ≤ t then t - h else h - t) Q₂ :=
        coprime_add_iff_dist (twoShiftCenter_add_h_mod_Q2 hQ₂_pos h12 h13 h23 L h r)
      have hc3 : Nat.Coprime (twoShiftCenter h12 h13 h23 L h r + t) Q₃ ↔
          Nat.Coprime (r + t) Q₃ :=
        modEq_coprime_iff ((twoShiftCenter_mod_Q3 h12 h13 h23 L h r).add_right t)
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨hc1.mp h1, hc2.mp h2, hc3.mp h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨hc1.mpr h1, hc2.mpr h2⟩, hc3.mpr h3⟩
    simp only [hcop_iff]
  simp_rw [h_ind]
  calc
    ∑ h ∈ Finset.Icc 0 L, ∑ r ∈ Finset.range Q₃, ∑ t ∈ Finset.Icc 1 L,
        (if Nat.Coprime t Q₁ ∧ Nat.Coprime (if h ≤ t then t - h else h - t) Q₂ ∧
            Nat.Coprime (r + t) Q₃ then 1 else 0)
      = ∑ h ∈ Finset.Icc 0 L, ∑ t ∈ Finset.Icc 1 L, ∑ r ∈ Finset.range Q₃,
          (if Nat.Coprime t Q₁ ∧ Nat.Coprime (if h ≤ t then t - h else h - t) Q₂ ∧
              Nat.Coprime (r + t) Q₃ then 1 else 0) := by
            refine Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ = ∑ t ∈ Finset.Icc 1 L, ∑ h ∈ Finset.Icc 0 L, ∑ r ∈ Finset.range Q₃,
          (if Nat.Coprime t Q₁ ∧ Nat.Coprime (if h ≤ t then t - h else h - t) Q₂ ∧
              Nat.Coprime (r + t) Q₃ then 1 else 0) := Finset.sum_comm
    _ = ∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t Q₁),
          (Nat.totient Q₃ * (coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t))) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t ht => ?_
            simp only [Finset.mem_Icc] at ht
            split_ifs with ht1
            · calc
                ∑ h ∈ Finset.Icc 0 L, ∑ r ∈ Finset.range Q₃,
                    (if Nat.Coprime t Q₁ ∧ Nat.Coprime (if h ≤ t then t - h else h - t) Q₂ ∧
                        Nat.Coprime (r + t) Q₃ then 1 else 0)
                  = ∑ h ∈ Finset.Icc 0 L,
                      if Nat.Coprime (if h ≤ t then t - h else h - t) Q₂ then
                        ∑ r ∈ Finset.range Q₃, (if Nat.Coprime (r + t) Q₃ then 1 else 0)
                      else 0 := by
                        refine Finset.sum_congr rfl fun h _ => ?_
                        by_cases hh : Nat.Coprime (if h ≤ t then t - h else h - t) Q₂
                        · rw [ite_eq_left_iff.mpr (fun hn => (hn hh).elim)]
                          refine Finset.sum_congr rfl fun r _ => ?_
                          exact if_congr ⟨fun h => h.2.2, fun hr => ⟨ht1, hh, hr⟩⟩ rfl rfl
                        · rw [ite_eq_right_iff.mpr (fun hp => (hh hp).elim)]
                          refine Finset.sum_eq_zero fun r _ => ?_
                          exact ite_eq_right_iff.mpr fun h => (hh h.2.1).elim
                _ = ∑ h ∈ Finset.Icc 0 L,
                      if Nat.Coprime (if h ≤ t then t - h else h - t) Q₂ then
                        Nat.totient Q₃
                      else 0 := by
                        refine Finset.sum_congr rfl fun h _ => ?_
                        refine if_congr Iff.rfl ?_ rfl
                        rw [← Finset.card_filter, card_filter_coprime_add_range Q₃ t hQ₃]
                _ = ((Finset.Icc 0 L).filter
                      (fun h => Nat.Coprime (if h ≤ t then t - h else h - t) Q₂)).card *
                    Nat.totient Q₃ := by
                      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                _ = Nat.totient Q₃ * (coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t)) := by
                      rw [card_filter_dist_coprime hQ₂ ht.1 ht.2, mul_comm]
            · refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun r _ => ?_
              simp [ht1]
    _ = Nat.totient Q₃ *
          ∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t Q₁),
            (coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t)) := by
              rw [Finset.mul_sum]

theorem exists_center_ge_twoShift_mean {Q₁ Q₂ Q₃ L : ℕ}
    (hQ₂ : 1 < Q₂) (hQ₃ : 0 < Q₃)
    (h12 : Q₁.Coprime Q₂) (h13 : Q₁.Coprime Q₃) (h23 : Q₂.Coprime Q₃) :
    ∃ X : ℕ,
      ((Nat.totient Q₃ : ℝ) / ((Q₃ : ℝ) * ((L + 1 : ℕ) : ℝ))) *
        ((∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t Q₁),
            (coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t)) : ℕ) : ℝ) ≤
        (shiftedPosCount (Q₁ * Q₂ * Q₃) X L : ℝ) := by
  let S := (Finset.Icc 0 L) ×ˢ (Finset.range Q₃)
  have hSne : S.Nonempty := by
    refine ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.left_mem_Icc.mpr (Nat.zero_le L),
      Finset.mem_range.mpr hQ₃⟩⟩
  have hScard : S.card = (L + 1) * Q₃ := by
    simp [S, Finset.card_product, Nat.card_Icc]
  set f : ℕ × ℕ → ℕ := fun hr =>
    shiftedPosCount (Q₁ * Q₂ * Q₃) (twoShiftCenter h12 h13 h23 L hr.1 hr.2) L
  have hsum : ∑ p ∈ S, f p =
      Nat.totient Q₃ *
        ∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t Q₁),
          (coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t)) := by
    rw [Finset.sum_product]
    exact twoShift_exact_sum hQ₂ hQ₃ h12 h13 h23
  obtain ⟨⟨h, r⟩, _, hmax⟩ := Finset.exists_max_image S f hSne
  refine ⟨twoShiftCenter h12 h13 h23 L h r, ?_⟩
  have hbound : ∑ p ∈ S, f p ≤ S.card * f (h, r) := by
    calc ∑ p ∈ S, f p ≤ ∑ _p ∈ S, f (h, r) := Finset.sum_le_sum fun p hp => hmax p hp
      _ = S.card * f (h, r) := by rw [Finset.sum_const, smul_eq_mul]
  rw [hsum, hScard] at hbound
  have hboundR : ((Nat.totient Q₃ *
        ∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t Q₁),
          (coprimeCountUpTo Q₂ t + coprimeCountUpTo Q₂ (L - t)) : ℕ) : ℝ) ≤
      (((L + 1) * Q₃ * f (h, r) : ℕ) : ℝ) := by exact_mod_cast hbound
  have hden : (0 : ℝ) < (Q₃ : ℝ) * ((L + 1 : ℕ) : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  push_cast at hboundR ⊢
  have hcomm :
      (f (h, r) : ℝ) * ((Q₃ : ℝ) * ((L : ℝ) + 1)) = ((L : ℝ) + 1) * (Q₃ : ℝ) * (f (h, r) : ℝ) := by
    ring
  rw [hcomm]
  exact hboundR

end GranvilleLumley
