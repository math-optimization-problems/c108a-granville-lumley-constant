module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting

public section

namespace GranvilleLumley.MertensBand

open Filter Finset
open scoped Topology Nat BigOperators

noncomputable def mertensFirst (x : ℝ) : ℝ :=
  ∑ q ∈ (⌊x⌋₊).primesLE, Real.log (q : ℝ) / (q : ℝ)

noncomputable def bandRecipSum (A B : ℕ) : ℝ :=
  ∑ q ∈ B.primesLE.filter (fun q => A < q), (1 : ℝ) / (q : ℝ)

noncomputable def bandEulerInv (A B : ℕ) : ℝ :=
  ∏ q ∈ B.primesLE.filter (fun q => A < q), (1 - (1 : ℝ) / (q : ℝ))⁻¹

theorem mertensFirst_def (x : ℝ) :
    mertensFirst x = ∑ q ∈ (⌊x⌋₊).primesLE, Real.log (q : ℝ) / (q : ℝ) := by rfl

theorem bandRecipSum_def (A B : ℕ) :
    bandRecipSum A B = ∑ q ∈ B.primesLE.filter (fun q => A < q), (1 : ℝ) / (q : ℝ) := by rfl

theorem bandEulerInv_def (A B : ℕ) :
    bandEulerInv A B = ∏ q ∈ B.primesLE.filter (fun q => A < q), (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by rfl

private lemma log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hfact : Real.log ((n + 1).factorial : ℝ) =
        Real.log ((n + 1 : ℕ) : ℝ) + Real.log (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hn1_pos.ne' (by positivity)]
    constructor
    · have hlog_step : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
        have h1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) =
            Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :=
          (Real.log_div hn1_pos.ne' hn_pos.ne').symm
        rw [h1]
        have hle := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
          push_cast; field_simp [hn_pos.ne']; ring
        rw [hsub] at hle
        have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
        rwa [mul_one_div_cancel hn_pos.ne'] at hmul
      rw [hfact]; push_cast at hlog_step ⊢; linarith [ih.1]
    · have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hn_pos (by push_cast; linarith)
      rw [hfact]; push_cast at hlog_mono ⊢; nlinarith [ih.2]

theorem mertens_first_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |mertensFirst x - Real.log x| ≤ C := by
  have hsum_err : Summable (fun n : ℕ => Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    have hbd : ∀ n : ℕ, 2 ≤ n →
        Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 4 * ((n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hlog_bd : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 / 2 : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ))
        rw [Real.log_rpow hn_pos] at this; linarith
      have h1 : Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
          (2 * (n : ℝ) ^ (1 / 2 : ℝ)) / ((n : ℝ) * ((n : ℝ) / 2)) :=
        div_le_div₀ (by positivity) hlog_bd (by positivity) (by nlinarith)
      have h2 : (2 * (n : ℝ) ^ (1 / 2 : ℝ)) / ((n : ℝ) * ((n : ℝ) / 2)) =
          4 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [show (n : ℝ) * ((n : ℝ) / 2) = (n : ℝ) ^ (2 : ℝ) / 2 by rw [Real.rpow_two]; ring,
          div_div_eq_mul_div,
          show 2 * (n : ℝ) ^ (1 / 2 : ℝ) * 2 = 4 * (n : ℝ) ^ (1 / 2 : ℝ) by ring,
          mul_div_assoc, ← Real.rpow_sub hn_pos]
        norm_num
      linarith
    have hp : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left 4
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => 4 * ((n : ℝ) ^ (-(3 / 2 : ℝ)))) hp ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnn : 0 ≤ Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      apply div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    rw [Real.norm_of_nonneg hnn]
    exact hbd n hn
  let C₀ : ℝ := ∑' n : ℕ, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
  have hC₀_nn : 0 ≤ C₀ := tsum_nonneg fun k => by
    by_cases hk : 2 ≤ k
    · apply div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    · interval_cases k <;> simp
  refine ⟨Real.log 4 + C₀ + 1 + Real.log 2, by positivity, fun x hx => ?_⟩
  let n : ℕ := ⌊x⌋₊
  have hn2 : 2 ≤ n := (Nat.le_floor_iff (by linarith)).mpr hx
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_fl : |Real.log x - Real.log (n : ℝ)| ≤ Real.log 2 := by
    rw [abs_le]
    have hle1 : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hle2 : x ≤ 2 * (n : ℝ) := by
      have := Nat.lt_floor_add_one x
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    constructor
    · linarith [Real.log_le_log hn_pos hle1, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    · have := Real.log_le_log (by linarith : 0 < x) hle2
      rw [Real.log_mul (by norm_num) hn_pos.ne'] at this; linarith
  have hlog_fact_eq : Real.log (n.factorial : ℝ) =
      ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
    have hprod : n.factorial = ∏ p ∈ n.primesLE, p ^ (n.factorial.factorization p) := by
      have h1 : n.factorial.factorization.prod (fun p k => p ^ k) = n.factorial :=
        Nat.prod_factorization_pow_eq_self hne
      conv_lhs => rw [← h1]
      exact Finset.prod_subset (fun p hp => by
        simp only [Nat.support_factorization, Nat.mem_primeFactors] at hp
        exact Nat.mem_primesLE.mpr ⟨hp.1.dvd_factorial.mp hp.2.1, hp.1⟩)
        (fun p _ hp => by simp [Finsupp.notMem_support_iff.mp hp])
    conv_lhs => rw [hprod]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hp0 : p ≠ 0 := (Nat.mem_primesLE.mp hp).2.ne_zero
      exact_mod_cast pow_ne_zero (n.factorial.factorization p) hp0
  have hv_bd : ∀ p ∈ n.primesLE,
      (n : ℝ) / (p : ℝ) - 1 ≤ (n.factorial.factorization p : ℝ) ∧
      (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hmult_eq : (n.factorial.factorization p : ENat) = emultiplicity p n.factorial := by
      rw [Nat.factorization_def n.factorial hpp]
      exact (FiniteMultiplicity.emultiplicity_eq_multiplicity
        (Nat.finiteMultiplicity_iff.mpr ⟨hpp.ne_one, Nat.factorial_pos n⟩)).symm
    constructor
    · have hdiv_le : n / p ≤ n.factorial.factorization p := by
        have hpos_b : Nat.log p n < n + 1 :=
          Nat.log_lt_of_lt_pow (by omega : n ≠ 0) (by
            calc n < 2 ^ n := Nat.lt_two_pow_self
              _ ≤ p ^ n := Nat.pow_le_pow_left hpp.two_le n
              _ < p ^ (n + 1) := Nat.pow_lt_pow_right hpp.one_lt (Nat.lt_succ_self n))
        have hleg := Nat.Prime.emultiplicity_factorial hpp hpos_b
        have hsum_le : n / p ≤ ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i := by
          have h1mem : 1 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
          have h := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1mem
          simpa [pow_one] using h
        have hfeq : n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i := by
          exact_mod_cast hmult_eq.trans hleg
        omega
      have hfl_lb : (n : ℝ) / (p : ℝ) - 1 ≤ (n / p : ℕ) := by
        have hdiv := Nat.div_add_mod n p
        have hmod := Nat.mod_lt n hpp.pos
        have hr_nat : n < (n / p + 1) * p := by
          rw [add_mul, one_mul, mul_comm (n / p) p]; omega
        have hr : (n : ℝ) < ((n / p : ℕ) + 1) * (p : ℝ) := by exact_mod_cast hr_nat
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < p)).mpr hr
        linarith
      exact hfl_lb.trans (by exact_mod_cast hdiv_le)
    · have hub_enat := Nat.Prime.emultiplicity_factorial_le_div_pred hpp n
      have hnat_ub : n.factorial.factorization p ≤ n / (p - 1) := by
        exact_mod_cast hmult_eq.trans_le hub_enat
      have hdiv_r : ((n / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
        have hp1_r : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [le_div_iff₀ hp1_r]
        have hmul : (n / (p - 1)) * (p - 1) ≤ n := Nat.div_mul_le_self n (p - 1)
        have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) hpp.one_lt.le
        rw [← hsub]; exact_mod_cast hmul
      have halg : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
      exact ((by exact_mod_cast hnat_ub : (n.factorial.factorization p : ℝ) ≤ (n / (p - 1) : ℕ)).trans hdiv_r).trans_eq halg
  have hsum_err_le : ∑ p ∈ n.primesLE, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ C₀ := by
    refine hsum_err.sum_le_tsum n.primesLE fun k _ => ?_
    by_cases hk : 2 ≤ k
    · apply div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    · interval_cases k <;> simp
  have hθ_le : ∑ p ∈ n.primesLE, Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
    simpa [Chebyshev.theta_eq_sum_primesLE_log] using Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hlog_fact_diff : |Real.log (n.factorial : ℝ) - (n : ℝ) * mertensFirst (n : ℝ)| ≤
      (n : ℝ) * (Real.log 4 + C₀) := by
    rw [hlog_fact_eq]
    have hfl_n : mertensFirst (n : ℝ) = ∑ p ∈ n.primesLE, Real.log (p : ℝ) / (p : ℝ) := by
      simp [mertensFirst]
    rw [hfl_n, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ n.primesLE, ((n.factorial.factorization p : ℝ) * Real.log (p : ℝ) -
            (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)))|
        ≤ ∑ p ∈ n.primesLE, |(n.factorial.factorization p : ℝ) * Real.log (p : ℝ) -
            (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ n.primesLE, (Real.log (p : ℝ) +
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          obtain ⟨hlb, hub⟩ := hv_bd p hp
          have heq1 : (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) -
              (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) =
              ((n.factorial.factorization p : ℝ) - (n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
          rw [heq1, abs_mul, abs_of_nonneg hlogp_nn]
          have habs_v : |(n.factorial.factorization p : ℝ) - (n : ℝ) / (p : ℝ)| ≤
              1 + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hnn_err : 0 ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
              div_nonneg hn_pos.le (by nlinarith)
            rw [abs_le]; constructor <;> linarith
          calc |(n.factorial.factorization p : ℝ) - (n : ℝ) / (p : ℝ)| * Real.log (p : ℝ)
              ≤ (1 + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right habs_v hlogp_nn
            _ = Real.log (p : ℝ) + (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
      _ = (∑ p ∈ n.primesLE, Real.log (p : ℝ)) +
            (n : ℝ) * ∑ p ∈ n.primesLE, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (n : ℝ) * (Real.log 4 + C₀) := by nlinarith
  have hstirl := log_factorial_bounds (by omega : 1 ≤ n)
  have hnat_bd : |mertensFirst (n : ℝ) - Real.log (n : ℝ)| ≤ Real.log 4 + C₀ + 1 := by
    have h1 : |(n : ℝ) * mertensFirst (n : ℝ) - (n : ℝ) * Real.log (n : ℝ)| ≤
        (n : ℝ) * (Real.log 4 + C₀ + 1) := by
      have hst : |Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log (n : ℝ)| ≤ (n : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hstirl.1, hstirl.2]
      have htri := abs_sub_le ((n : ℝ) * mertensFirst (n : ℝ))
        (Real.log (n.factorial : ℝ)) ((n : ℝ) * Real.log (n : ℝ))
      rw [abs_sub_comm ((n : ℝ) * mertensFirst (n : ℝ)) (Real.log (n.factorial : ℝ))] at htri
      linarith
    rw [← mul_sub, abs_mul, abs_of_pos hn_pos] at h1
    exact le_of_mul_le_mul_left h1 hn_pos
  have hfl_eq : mertensFirst x = mertensFirst (n : ℝ) := by simp [mertensFirst, n]
  rw [hfl_eq]
  have htri := abs_sub_le (mertensFirst (n : ℝ)) (Real.log (n : ℝ)) (Real.log x)
  rw [abs_sub_comm (Real.log (n : ℝ)) (Real.log x)] at htri
  linarith

lemma bandRecipSum_abel {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    bandRecipSum A B =
      mertensFirst (B : ℝ) / Real.log (B : ℝ) -
      mertensFirst (A : ℝ) / Real.log (A : ℝ) +
      ∑ n ∈ Finset.Ico A B,
        mertensFirst (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp only [bandRecipSum, Finset.Ico_self, Finset.sum_empty, sub_self, add_zero]
    have hemp : A.primesLE.filter (fun q => A < q) = ∅ := by
      ext q; simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
  | succ B hAB ih =>
    have hlogB1 : 0 < Real.log ((B + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < B + 1))
    rw [Finset.sum_Ico_succ_top hAB]
    have hins : (B + 1).primesLE.filter (fun q => A < q) =
        if (B + 1).Prime then insert (B + 1) (B.primesLE.filter (fun q => A < q))
        else B.primesLE.filter (fun q => A < q) := by
      ext q; split_ifs with hp <;> simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_insert]
      · constructor
        · rintro ⟨⟨hle, hqp⟩, hgt⟩
          rcases hle.eq_or_lt with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨by omega, hqp⟩, hgt⟩
        · rintro (rfl | ⟨⟨hle, hqp⟩, hgt⟩)
          · exact ⟨⟨le_rfl, hp⟩, by omega⟩
          · exact ⟨⟨by omega, hqp⟩, hgt⟩
      · constructor
        · rintro ⟨⟨hle, hqp⟩, hgt⟩
          have hne : q ≠ B + 1 := fun heq => hp (heq ▸ hqp)
          exact ⟨⟨by omega, hqp⟩, hgt⟩
        · rintro ⟨⟨hle, hqp⟩, hgt⟩
          exact ⟨⟨by omega, hqp⟩, hgt⟩
    have hnotmem : B + 1 ∉ B.primesLE.filter (fun q => A < q) := by
      simp only [Finset.mem_filter, Nat.mem_primesLE]; omega
    have hm1_step : mertensFirst ((B + 1 : ℕ) : ℝ) =
        mertensFirst (B : ℝ) + if (B + 1).Prime then Real.log ((B + 1 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) else 0 := by
      simp only [mertensFirst, Nat.floor_natCast, Nat.primesLE_succ]
      split_ifs with hp
      · rw [Finset.sum_insert (by simp [Nat.mem_primesLE])]; ring
      · ring
    simp only [bandRecipSum] at ih ⊢
    rw [hins, hm1_step]
    split_ifs with hp
    · rw [Finset.sum_insert hnotmem, ih]
      field_simp [hlogB1.ne']
      ring
    · rw [ih]; ring

private lemma sum_Ico_telescope (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ico A B, (f (n + 1) - f n) = f B - f A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih => rw [Finset.sum_Ico_succ_top hAB, ih]; ring

theorem bandRecipSum_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {A B : ℕ}, 2 ≤ A → A ≤ B →
      |bandRecipSum A B - Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))| ≤ K / Real.log (A : ℝ) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := mertens_first_bound
  refine ⟨4 * C₁ + 4, by positivity, fun {A B} hA hAB => ?_⟩
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  let E : ℕ → ℝ := fun n => mertensFirst (n : ℝ) - Real.log (n : ℝ)
  have hE_bd : ∀ n : ℕ, 2 ≤ n → |E n| ≤ C₁ := fun n hn => hC₁ (n : ℝ) (by exact_mod_cast hn)
  rw [bandRecipSum_abel hA hAB]
  have hsplit :
      mertensFirst (B : ℝ) / Real.log (B : ℝ) - mertensFirst (A : ℝ) / Real.log (A : ℝ) +
        ∑ n ∈ Finset.Ico A B,
          mertensFirst (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
      (∑ n ∈ Finset.Ico A B,
        Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
      (E B / Real.log (B : ℝ) - E A / Real.log (A : ℝ) +
        ∑ n ∈ Finset.Ico A B,
          E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
    have hhead : mertensFirst (B : ℝ) / Real.log (B : ℝ) - mertensFirst (A : ℝ) / Real.log (A : ℝ) =
        E B / Real.log (B : ℝ) - E A / Real.log (A : ℝ) := by
      dsimp only [E]
      field_simp [hlogA_pos.ne', hlogB_pos.ne']
      ring
    have hsum : ∑ n ∈ Finset.Ico A B,
          mertensFirst (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Finset.Ico A B,
          Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
        (∑ n ∈ Finset.Ico A B,
          E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [E]; ring
    linarith
  rw [hsplit]
  have htel_inv : ∑ n ∈ Finset.Ico A B,
      (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
      1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) := by
    have h := sum_Ico_telescope (fun n => -(1 / Real.log (n : ℝ))) hAB
    simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using h
  have hdiff_nn : ∀ n ∈ Finset.Ico A B,
      0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := fun n hn => by
    have hn2 : 2 ≤ n := le_trans hA (Finset.mem_Ico.mp hn).1
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hln hle)
  have herr_sum : |∑ n ∈ Finset.Ico A B,
      E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤ C₁ / Real.log (A : ℝ) := by
    calc |∑ n ∈ Finset.Ico A B, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Ico A B, |E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico A B, C₁ * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [abs_mul, abs_of_nonneg (hdiff_nn n hn)]
          exact mul_le_mul_of_nonneg_right (hE_bd n (le_trans hA (Finset.mem_Ico.mp hn).1)) (hdiff_nn n hn)
      _ = C₁ * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) := by rw [← Finset.mul_sum, htel_inv]
      _ ≤ C₁ / Real.log (A : ℝ) := by
          have : 0 ≤ C₁ / Real.log (B : ℝ) := div_nonneg hC₁_nn hlogB_pos.le
          have : C₁ * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) =
              C₁ / Real.log (A : ℝ) - C₁ / Real.log (B : ℝ) := by ring
          linarith
  have htel_loglog : ∑ n ∈ Finset.Ico A B,
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
    rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne']
    exact sum_Ico_telescope (fun n => Real.log (Real.log (n : ℝ))) hAB
  have hmain_diff : |(∑ n ∈ Finset.Ico A B,
      Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))| ≤ 1 / Real.log (A : ℝ) := by
    rw [← htel_loglog, ← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.Ico A B,
            (Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))|
        ≤ ∑ n ∈ Finset.Ico A B,
            |Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico A B, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := le_trans hA (Finset.mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hln1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
          have hlog_inc : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 := by
            rw [← Real.log_div (by positivity) hn_pos.ne']
            have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) hn_pos)
            have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
              push_cast; field_simp [hn_pos.ne']; ring
            have h1n : 1 / (n : ℝ) ≤ 1 := by
              rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
            linarith
          have hlog_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_le_log hn_pos (by push_cast; linarith)
          have hlow : 1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ≤
              Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
            have hinv := Real.log_le_sub_one_of_pos (div_pos hln hln1)
            rw [Real.log_div hln.ne' hln1.ne'] at hinv
            linarith
          have hup : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
              Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 := by
            rw [← Real.log_div hln1.ne' hln.ne']
            exact Real.log_le_sub_one_of_pos (div_pos hln1 hln)
          have hterm_eq : Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
              1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
            field_simp [hln.ne', hln1.ne']
          have hgap : (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1) -
              (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) ≤
              1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
            have hident : (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1) -
                (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) =
                (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
                  (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
              field_simp [hln.ne', hln1.ne']
            rw [hident]
            have := mul_le_mul_of_nonneg_right hlog_inc (hdiff_nn n hn)
            linarith
          rw [hterm_eq, abs_le]
          constructor <;> linarith [hdiff_nn n hn]
      _ = 1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) := htel_inv
      _ ≤ 1 / Real.log (A : ℝ) := by linarith [div_nonneg zero_le_one hlogB_pos.le]
  have hEB : |E B / Real.log (B : ℝ)| ≤ C₁ / Real.log (A : ℝ) := by
    rw [abs_div, abs_of_pos hlogB_pos]
    calc |E B| / Real.log (B : ℝ) ≤ C₁ / Real.log (B : ℝ) :=
          div_le_div_of_nonneg_right (hE_bd B (le_trans hA hAB)) hlogB_pos.le
      _ ≤ C₁ / Real.log (A : ℝ) :=
          div_le_div_of_nonneg_left hC₁_nn hlogA_pos
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hAB))
  have hEA : |E A / Real.log (A : ℝ)| ≤ C₁ / Real.log (A : ℝ) := by
    rw [abs_div, abs_of_pos hlogA_pos]
    exact div_le_div_of_nonneg_right (hE_bd A hA) hlogA_pos.le
  have h1 := abs_le.mp hmain_diff
  have h2 := abs_le.mp hEB
  have h3 := abs_le.mp hEA
  have h4 := abs_le.mp herr_sum
  have hdiv_eq : (4 * C₁ + 4) / Real.log (A : ℝ) =
      4 * (C₁ / Real.log (A : ℝ)) + 4 * (1 / Real.log (A : ℝ)) := by ring
  rw [abs_le, hdiv_eq]
  constructor <;> linarith [div_nonneg hC₁_nn hlogA_pos.le, div_nonneg zero_le_one hlogA_pos.le]

theorem bandEulerInv_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun p : ℕ => bandEulerInv ⌊(p : ℝ) ^ a⌋₊ ⌊(p : ℝ) ^ b⌋₊) atTop (𝓝 (b / a)) := by
  obtain ⟨K, hK_nn, hK⟩ := bandRecipSum_bound
  have hpa : Tendsto (fun p : ℕ => (p : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hpb : Tendsto (fun p : ℕ => (p : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop (ha.trans hab)).comp tendsto_natCast_atTop_atTop
  have hlog_tendsto : Tendsto (fun p : ℕ =>
      Real.log (bandEulerInv ⌊(p : ℝ) ^ a⌋₊ ⌊(p : ℝ) ^ b⌋₊)) atTop (𝓝 (Real.log (b / a))) := by
    have hev : ∀ᶠ p : ℕ in atTop,
        2 ≤ ⌊(p : ℝ) ^ a⌋₊ ∧ ⌊(p : ℝ) ^ a⌋₊ ≤ ⌊(p : ℝ) ^ b⌋₊ ∧ 2 ≤ p := by
      filter_upwards [hpa.eventually_ge_atTop 2, eventually_ge_atTop 2] with p hpa2 hp2
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
      refine ⟨(Nat.le_floor_iff (by linarith)).mpr hpa2,
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hp1 hab.le), hp2⟩
    have hlog_ratio_tendsto : Tendsto (fun p : ℕ =>
        Real.log (Real.log ((⌊(p : ℝ) ^ b⌋₊ : ℝ)) / Real.log ((⌊(p : ℝ) ^ a⌋₊ : ℝ))))
        atTop (𝓝 (Real.log (b / a))) := by
      have hdiv_t : Tendsto (fun p : ℕ =>
          Real.log ((⌊(p : ℝ) ^ b⌋₊ : ℝ)) / Real.log ((⌊(p : ℝ) ^ a⌋₊ : ℝ)))
          atTop (𝓝 (b / a)) := by
        have hfl_log : ∀ c : ℝ, 0 < c →
            Tendsto (fun p : ℕ => Real.log ((⌊(p : ℝ) ^ c⌋₊ : ℝ)) / Real.log (p : ℝ)) atTop (𝓝 c) := by
          intro c hc
          have hpc : Tendsto (fun p : ℕ => (p : ℝ) ^ c) atTop atTop :=
            (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
          have hlogp : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
            Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (g := fun p : ℕ => c - Real.log 2 / Real.log (p : ℝ))
            (h := fun _ => c) ?_ tendsto_const_nhds ?_ ?_
          · simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlogp)
          · filter_upwards [hpc.eventually_ge_atTop 2, eventually_ge_atTop 2] with p hpc2 hp2
            have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
            have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
            have hfl_ge : (p : ℝ) ^ c / 2 ≤ (⌊(p : ℝ) ^ c⌋₊ : ℝ) := by
              have h1 := Nat.lt_floor_add_one ((p : ℝ) ^ c)
              linarith
            have hlog_ge := Real.log_le_log (by linarith) hfl_ge
            rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hp_pos] at hlog_ge
            rw [le_div_iff₀ hlp]
            have : (c - Real.log 2 / Real.log (p : ℝ)) * Real.log (p : ℝ) =
                c * Real.log (p : ℝ) - Real.log 2 := by field_simp [hlp.ne']
            linarith
          · filter_upwards [hpc.eventually_ge_atTop 2, eventually_ge_atTop 2] with p hpc2 hp2
            have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
            have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
            have hfl_pos : (0 : ℝ) < (⌊(p : ℝ) ^ c⌋₊ : ℝ) := by
              have h2 : 2 ≤ ⌊(p : ℝ) ^ c⌋₊ := Nat.le_floor hpc2
              exact_mod_cast (by omega : 0 < ⌊(p : ℝ) ^ c⌋₊)
            have hlog_le := Real.log_le_log hfl_pos (Nat.floor_le (by linarith))
            rw [Real.log_rpow hp_pos] at hlog_le
            rwa [div_le_iff₀ hlp]
        have hquot := (hfl_log b (ha.trans hab)).div (hfl_log a ha) ha.ne'
        refine hquot.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with p hp2
        have hlp_ne : Real.log (p : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
        dsimp only [Pi.div_apply]
        field_simp [hlp_ne]
      exact (Real.continuousAt_log (div_pos (ha.trans hab) ha).ne').tendsto.comp hdiv_t
    have hA_atTop : Tendsto (fun p : ℕ => (⌊(p : ℝ) ^ a⌋₊ : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hpa.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
      filter_upwards with p
      linarith [Nat.lt_floor_add_one ((p : ℝ) ^ a)]
    have hbound_zero : Tendsto (fun p : ℕ =>
        K / Real.log ((⌊(p : ℝ) ^ a⌋₊ : ℝ)) + 1 / ((⌊(p : ℝ) ^ a⌋₊ : ℝ) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun p : ℕ => K / Real.log ((⌊(p : ℝ) ^ a⌋₊ : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hA_atTop)
      have h2 : Tendsto (fun p : ℕ => 1 / ((⌊(p : ℝ) ^ a⌋₊ : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hA_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
      simpa using h1.add h2
    have hdiff_zero : Tendsto (fun p : ℕ =>
        Real.log (bandEulerInv ⌊(p : ℝ) ^ a⌋₊ ⌊(p : ℝ) ^ b⌋₊) -
        Real.log (Real.log ((⌊(p : ℝ) ^ b⌋₊ : ℝ)) / Real.log ((⌊(p : ℝ) ^ a⌋₊ : ℝ))))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hbound_zero
      filter_upwards [hev] with p ⟨hA2, hAB, _⟩
      rw [Real.norm_eq_abs]
      let A := ⌊(p : ℝ) ^ a⌋₊
      let B := ⌊(p : ℝ) ^ b⌋₊
      have hfac_pos : ∀ q ∈ B.primesLE.filter (fun q => A < q), 0 < (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
        intro q hq
        have hqp : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
        exact inv_pos.mpr (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
      have hlog_prod : Real.log (bandEulerInv A B) =
          ∑ q ∈ B.primesLE.filter (fun q => A < q), -Real.log (1 - (1 : ℝ) / (q : ℝ)) := by
        simp only [bandEulerInv]
        rw [Real.log_prod fun q hq => (hfac_pos q hq).ne']
        refine Finset.sum_congr rfl fun q _ => Real.log_inv _
      have hterm_diff : ∀ q ∈ B.primesLE.filter (fun q => A < q),
          0 ≤ -Real.log (1 - (1 : ℝ) / (q : ℝ)) - 1 / (q : ℝ) ∧
          -Real.log (1 - (1 : ℝ) / (q : ℝ)) - 1 / (q : ℝ) ≤ 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
        intro q hq
        have hqp : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
        have hpos1 : 0 < 1 - (1 : ℝ) / (q : ℝ) := by
          rw [sub_pos, div_lt_one (by linarith)]; linarith
        constructor
        · linarith [Real.log_le_sub_one_of_pos hpos1]
        · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
          rw [Real.log_inv] at hinv
          have halg : (1 - (1 : ℝ) / (q : ℝ))⁻¹ - 1 = 1 / (q : ℝ) + 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
            field_simp [(by linarith : (q : ℝ) ≠ 0), (by linarith : (q : ℝ) - 1 ≠ 0)]; ring
          linarith
      have herr_tail : |Real.log (bandEulerInv A B) - bandRecipSum A B| ≤ 1 / ((A : ℝ) - 1) := by
        rw [hlog_prod, bandRecipSum, ← Finset.sum_sub_distrib]
        have hnn : 0 ≤ ∑ q ∈ B.primesLE.filter (fun q => A < q),
            (-Real.log (1 - (1 : ℝ) / (q : ℝ)) - 1 / (q : ℝ)) :=
          Finset.sum_nonneg fun q hq => (hterm_diff q hq).1
        rw [abs_of_nonneg hnn]
        have hsub : B.primesLE.filter (fun q => A < q) ⊆ Finset.Ico (A + 1) (B + 1) := fun q hq => by
          have hm := Finset.mem_filter.mp hq
          have hle := (Nat.mem_primesLE.mp hm.1).1
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have htel : ∀ m : ℕ, A ≤ m →
            ∑ n ∈ Finset.Ico (A + 1) (m + 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
              1 / (A : ℝ) - 1 / (m : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Ico_succ_top (by omega : A + 1 ≤ m + 1), ih]
            push_cast; ring
        calc ∑ q ∈ B.primesLE.filter (fun q => A < q),
              (-Real.log (1 - (1 : ℝ) / (q : ℝ)) - 1 / (q : ℝ))
            ≤ ∑ q ∈ B.primesLE.filter (fun q => A < q), (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
              Finset.sum_le_sum fun q hq => (hterm_diff q hq).2
          _ ≤ ∑ n ∈ Finset.Ico (A + 1) (B + 1), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
                have hn2 : (2 : ℝ) ≤ n := by
                  have := (Finset.mem_Ico.mp hn).1
                  exact_mod_cast (by omega : 2 ≤ n)
                exact div_nonneg zero_le_one (by nlinarith)
          _ = ∑ n ∈ Finset.Ico (A + 1) (B + 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
              refine Finset.sum_congr rfl fun n hn => ?_
              have hn2 : (2 : ℝ) ≤ n := by
                have := (Finset.mem_Ico.mp hn).1
                exact_mod_cast (by omega : 2 ≤ n)
              field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0)]; ring
          _ = 1 / (A : ℝ) - 1 / (B : ℝ) := htel B hAB
          _ ≤ 1 / ((A : ℝ) - 1) := by
              have hA_r : (2 : ℝ) ≤ A := by exact_mod_cast hA2
              have hB_nn : 0 ≤ 1 / (B : ℝ) := by positivity
              have h1 : 1 / (A : ℝ) ≤ 1 / ((A : ℝ) - 1) :=
                one_div_le_one_div_of_le (by linarith) (by linarith)
              linarith
      have htri := abs_sub_le (Real.log (bandEulerInv A B)) (bandRecipSum A B)
        (Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)))
      linarith [hK hA2 hAB, herr_tail]
    have hsum := hdiff_zero.add hlog_ratio_tendsto
    rw [zero_add] at hsum
    exact hsum.congr fun p => by ring
  have hexp := (Real.continuous_exp.tendsto _).comp hlog_tendsto
  rw [Real.exp_log (div_pos (ha.trans hab) ha)] at hexp
  refine hexp.congr' ?_
  filter_upwards [hpa.eventually_ge_atTop 2, eventually_ge_atTop 2] with p hpa2 hp2
  have hpos : 0 < bandEulerInv ⌊(p : ℝ) ^ a⌋₊ ⌊(p : ℝ) ^ b⌋₊ := by
    apply Finset.prod_pos
    intro q hq
    have hqp : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
    exact inv_pos.mpr (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
  exact Real.exp_log hpos

end GranvilleLumley.MertensBand
