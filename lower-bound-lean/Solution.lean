module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Order.LiminfLimsup

import GranvilleLumley

@[expose] public section


namespace GranvilleLumley

def windowCoprimeCount (N : ℕ) (x : ℤ) (y : ℕ) : ℕ :=
  ((Finset.Icc x (x + y)).filter (fun n : ℤ => Nat.Coprime n.natAbs N)).card

noncomputable def maxCoprimeCount (N y : ℕ) : ℕ :=
  sSup (Set.range (fun x : ℤ => windowCoprimeCount N x y))

noncomputable def meanCoprimeCount (N y : ℕ) : ℝ :=
  ((y + 1 : ℕ) : ℝ) * ((Nat.totient N : ℝ) / (N : ℝ))

noncomputable def normalizedMax (p : ℕ) : ℝ :=
  (maxCoprimeCount (primorial p) (p ^ 2) : ℝ) /
    meanCoprimeCount (primorial p) (p ^ 2)

def primeAtTop : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}

noncomputable def C_108a : EReal :=
  Filter.limsup (fun p : ℕ => (normalizedMax p : EReal)) primeAtTop

private lemma primeAtTop_neBot : Filter.NeBot primeAtTop := by
  unfold primeAtTop
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  obtain ⟨N, hN⟩ := hs
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  exact ⟨p, hN p hpN, hp⟩

private lemma windowCoprimeCount_le_max (N : ℕ) (x : ℤ) (y : ℕ) :
    windowCoprimeCount N x y ≤ maxCoprimeCount N y := by
  unfold maxCoprimeCount
  refine le_csSup ?_ ⟨x, rfl⟩
  refine ⟨y + 1, ?_⟩
  rintro _ ⟨x', rfl⟩
  dsimp only
  unfold windowCoprimeCount
  have h1 : ((Finset.Icc x' (x' + y)).filter (fun n : ℤ => Nat.Coprime n.natAbs N)).card ≤
      (Finset.Icc x' (x' + y)).card := Finset.card_filter_le _ _
  have h2 : (Finset.Icc x' (x' + y)).card = y + 1 := by
    rw [Int.card_Icc]; omega
  exact h1.trans h2.le

theorem c108a_lower_bound :
    ((10819963 / 10000000 : ℝ) : EReal) ≤ C_108a ∧
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p.Prime →
      ∃ x : ℤ,
        (10819963 / 10000000 : ℝ) * meanCoprimeCount (primorial p) (p ^ 2) ≤
          (windowCoprimeCount (primorial p) x (p ^ 2) : ℝ) := by
  have hG1_pos : 0 < certBandG certSmooth certRough 2 (161 / 400 : ℝ) := by
    rw [certBandG1_eq]
    have h := CertData.checkCertProd_true
    unfold CertData.checkCertProd at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Rat.cast_def]
    exact div_pos (by exact_mod_cast h.1.1) (by exact_mod_cast CertData.certG1Rat.den_pos)
  have hG2_pos : 0 < certBandG certSmooth certRough (800 / 161 : ℝ) (137 / 400 : ℝ) := by
    rw [certBandG2_eq]
    have h := CertData.checkCertProd_true
    unfold CertData.checkCertProd at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Rat.cast_def]
    exact div_pos (by exact_mod_cast h.1.2) (by exact_mod_cast CertData.certG2Rat.den_pos)
  have hθ₁_eq : (2 : ℝ) / (161 / 400 : ℝ) = 800 / 161 := by norm_num
  have hθ₂_eq : ((161 * 137 : ℝ) / 160000) / (161 / 400 : ℝ) = 137 / 400 := by norm_num
  have hG2_pos' : 0 < certBandG certSmooth certRough (2 / (161 / 400 : ℝ))
      (((161 * 137 : ℝ) / 160000) / (161 / 400 : ℝ)) := by
    rwa [hθ₁_eq, hθ₂_eq]
  have hprod_gt : (10819963 / 10000000 : ℝ) <
      certBandG certSmooth certRough 2 (161 / 400 : ℝ) *
      certBandG certSmooth certRough (2 / (161 / 400 : ℝ))
        (((161 * 137 : ℝ) / 160000) / (161 / 400 : ℝ)) := by
    rw [hθ₁_eq, hθ₂_eq]
    exact certBandG_prod_gt_target
  obtain ⟨P₀, hP₀⟩ := twoShift_eventually_ge certSmooth certRough
    (θ₁ := 161 / 400) (θ₂ := (161 * 137 : ℝ) / 160000) (c := 10819963 / 10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hG1_pos hG2_pos' hprod_gt
  refine ⟨?_, P₀, hP₀⟩
  unfold C_108a
  have : Filter.NeBot primeAtTop := primeAtTop_neBot
  have hev : ∀ᶠ p : ℕ in primeAtTop,
      ((10819963 / 10000000 : ℝ) : EReal) ≤ (normalizedMax p : EReal) := by
    have hmem : {p : ℕ | P₀ ≤ p} ∩ {p : ℕ | p.Prime} ∈ primeAtTop :=
      Filter.inter_mem (Filter.mem_inf_of_left (Filter.mem_atTop P₀))
        (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    filter_upwards [hmem] with p ⟨hpP, hpPrime⟩
    obtain ⟨x, hx⟩ := hP₀ p hpP hpPrime
    rw [EReal.coe_le_coe_iff]
    unfold normalizedMax
    have hmu_pos : 0 < meanCoprimeCount (primorial p) (p ^ 2) := by
      unfold meanCoprimeCount
      have h1 : 0 < primorial p := primorial_pos p
      have h2 : 0 < Nat.totient (primorial p) := Nat.totient_pos.mpr h1
      positivity
    rw [le_div_iff₀ hmu_pos]
    have hmax : (windowCoprimeCount (primorial p) x (p ^ 2) : ℝ) ≤
        (maxCoprimeCount (primorial p) (p ^ 2) : ℝ) := by
      exact_mod_cast windowCoprimeCount_le_max (primorial p) x (p ^ 2)
    exact hx.trans hmax
  exact Filter.le_limsup_of_frequently_le hev.frequently

end GranvilleLumley
