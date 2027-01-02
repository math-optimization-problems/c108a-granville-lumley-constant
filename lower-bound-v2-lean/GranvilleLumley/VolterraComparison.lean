module

public import GranvilleLumley.CRTInterchange
public import GranvilleLumley.MertensBand
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

namespace GranvilleLumley.VolterraComparison

open Filter Finset
open scoped BigOperators Topology

structure VolterraProfile (A Umax : ℝ) where
  val : ℝ → ℝ
  anti : ℝ → ℝ
  lip : ℝ
  bound : ℝ
  lip_nonneg : 0 ≤ lip
  bound_nonneg : 0 ≤ bound
  anti_zero : anti 0 = 0
  val_bound : ∀ u, 0 ≤ u → u ≤ Umax → |val u| ≤ bound
  val_lip : ∀ u v, 0 ≤ u → u ≤ Umax → 0 ≤ v → v ≤ Umax → |val u - val v| ≤ lip * |u - v|
  anti_approx : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Umax →
    |anti b - anti a - (b - a) * val a| ≤ lip * (b - a) ^ 2

def bandOp (A : ℝ) (G : ℝ → ℝ) (u : ℝ) : ℝ :=
  G u - G (max 0 (u - A)) + G (max 0 (u - 1))

theorem bandOp_def (A : ℝ) (G : ℝ → ℝ) (u : ℝ) :
    bandOp A G u = G u - G (max 0 (u - A)) + G (max 0 (u - 1)) := by rfl

noncomputable def bandDensity (B : ℝ) (A_n B_n : ℕ) (u : ℝ) : ℝ :=
  (GranvilleLumley.CRTInterchange.bandAvoidCount ⌊B ^ u⌋₊ A_n B_n : ℝ) / B ^ u

theorem bandDensity_def (B : ℝ) (A_n B_n : ℕ) (u : ℝ) :
    bandDensity B A_n B_n u =
      (GranvilleLumley.CRTInterchange.bandAvoidCount ⌊B ^ u⌋₊ A_n B_n : ℝ) / B ^ u := by rfl

private lemma floor_div_nat_eq {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q) :
    ⌊x⌋₊ / q = ⌊x / (q : ℝ)⌋₊ := by
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  apply le_antisymm
  · refine (Nat.le_floor_iff (div_nonneg hx hq_r.le)).mpr ?_
    rw [le_div_iff₀ hq_r]
    have h1 : ((⌊x⌋₊ / q) * q : ℕ) ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ q
    have h2 : ((⌊x⌋₊ / q : ℕ) : ℝ) * (q : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le hx)
  · refine (Nat.le_div_iff_mul_le hq).mpr ?_
    refine (Nat.le_floor_iff hx).mpr ?_
    have h1 : (⌊x / (q : ℝ)⌋₊ : ℝ) ≤ x / (q : ℝ) := Nat.floor_le (div_nonneg hx hq_r.le)
    have h2 := (le_div_iff₀ hq_r).mp h1
    exact_mod_cast h2

lemma bandAvoidCount_le (x A B : ℕ) :
    GranvilleLumley.CRTInterchange.bandAvoidCount x A B ≤ x := by
  rw [GranvilleLumley.CRTInterchange.bandAvoidCount_def]
  calc ((Finset.Icc 1 x).filter _).card ≤ (Finset.Icc 1 x).card := Finset.card_filter_le _ _
    _ = x := by simp [Nat.card_Icc]

lemma bandDensity_bounds {B : ℝ} (hB : 0 < B) (A_n B_n : ℕ) (u : ℝ) :
    0 ≤ bandDensity B A_n B_n u ∧ bandDensity B A_n B_n u ≤ 1 := by
  unfold bandDensity
  have hpos : 0 < B ^ u := Real.rpow_pos_of_pos hB u
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hpos.le
  · rw [div_le_one hpos]
    have h1 : (GranvilleLumley.CRTInterchange.bandAvoidCount ⌊B ^ u⌋₊ A_n B_n : ℝ) ≤ (⌊B ^ u⌋₊ : ℝ) := by
      exact_mod_cast bandAvoidCount_le ⌊B ^ u⌋₊ A_n B_n
    exact h1.trans (Nat.floor_le hpos.le)

private lemma sum_log_bandAvoid_eq (x A B : ℕ) :
    let M := ∏ q ∈ B.primesLE.filter (fun q => A < q), q
    let S := (Finset.Icc 1 x).filter (fun n => n.Coprime M)
    let Pok := x.primesLE.filter (fun q => ¬ (A < q ∧ q ≤ B))
    ∑ n ∈ S, Real.log (n : ℝ) =
      ∑ q ∈ Pok, Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q) A B : ℝ) +
      ∑ q ∈ Pok, ∑ m ∈ Finset.Icc 2 (x + 1),
        Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ) := by
  intro M S Pok
  have hM_cop : ∀ q ∈ Pok, q.Coprime M := by
    intro q hq
    have hqm := Finset.mem_filter.mp hq
    have hqp : q.Prime := (Nat.mem_primesLE.mp hqm.1).2
    refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
    have hrm := Finset.mem_filter.mp hr
    have hrp : r.Prime := (Nat.mem_primesLE.mp hrm.1).2
    have hne : q ≠ r := by
      intro heq; subst heq
      exact hqm.2 ⟨hrm.2, (Nat.mem_primesLE.mp hrm.1).1⟩
    exact (Nat.coprime_primes hqp hrp).mpr hne
  have hcard_mul : ∀ q ∈ Pok, ∀ m : ℕ, 1 ≤ m →
      (S.filter (fun n => q ^ m ∣ n)).card =
      GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B := by
    intro q hq m _
    have hqp : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
    have hqm_pos : 0 < q ^ m := pow_pos hqp.pos m
    have hcop_qm : (q ^ m).Coprime M := (hM_cop q hq).pow_left m
    rw [GranvilleLumley.CRTInterchange.bandAvoidCount_def]
    refine Finset.card_bij (fun n _ => n / q ^ m) ?_ ?_ ?_
    · intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hdvd : q ^ m ∣ n := hn.2
      have hk_pos : 0 < n / q ^ m := Nat.div_pos (Nat.le_of_dvd hn.1.1.1 hdvd) hqm_pos
      have hk_le : n / q ^ m ≤ x / q ^ m := Nat.div_le_div_right hn.1.1.2
      have hmul : q ^ m * (n / q ^ m) = n := Nat.mul_div_cancel' hdvd
      have hk_cop : (n / q ^ m).Coprime M :=
        (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hn.1.2)).2
      exact ⟨⟨hk_pos, hk_le⟩, hk_cop⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨q ^ m * k, ?_, Nat.mul_div_cancel_left k hqm_pos⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨Nat.mul_pos hqm_pos hk.1.1, ?_⟩, hcop_qm.mul_left hk.2⟩, dvd_mul_right _ _⟩
      calc q ^ m * k ≤ q ^ m * (x / q ^ m) := Nat.mul_le_mul_left _ hk.1.2
        _ ≤ x := Nat.mul_div_le x (q ^ m)
  have hlog_n : ∀ n ∈ S,
      Real.log (n : ℝ) = ∑ q ∈ Pok, ∑ m ∈ Finset.Icc 1 (x + 1),
        if q ^ m ∣ n then Real.log (q : ℝ) else 0 := by
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn_le : n ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hn_cop : n.Coprime M := (Finset.mem_filter.mp hn).2
    have hprod : n = ∏ q ∈ Pok, q ^ (n.factorization q) := by
      have h1 : n.factorization.prod (fun q k => q ^ k) = n :=
        Nat.prod_factorization_pow_eq_self hn_pos.ne'
      conv_lhs => rw [← h1, Finsupp.prod]
      refine Finset.prod_subset (fun q hq => ?_) (fun q _ hq => by
        rw [Finsupp.notMem_support_iff.mp hq, pow_zero])
      simp only [Nat.support_factorization, Nat.mem_primeFactors] at hq
      refine Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd hn_pos hq.2.1).trans hn_le, hq.1⟩, ?_⟩
      rintro ⟨hAq, hqB⟩
      have hqM : q ∣ M := Finset.dvd_prod_of_mem _
        (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqB, hq.1⟩, hAq⟩)
      have hg : q ∣ Nat.gcd n M := Nat.dvd_gcd hq.2.1 hqM
      rw [hn_cop.gcd_eq_one] at hg
      exact hq.1.not_dvd_one hg
    conv_lhs => rw [hprod]
    rw [Nat.cast_prod, Real.log_prod fun q hq => by
      have hqp : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
      exact_mod_cast pow_ne_zero (n.factorization q) hqp.ne_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
    rw [Nat.cast_pow, Real.log_pow]
    have hfl_le : n.factorization q ≤ x + 1 := by
      have h2 : 2 ^ (n.factorization q) ≤ n :=
        (Nat.pow_le_pow_left hqp.two_le _).trans (Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n q))
      have hlt : n.factorization q < 2 ^ (n.factorization q) := Nat.lt_two_pow_self
      omega
    have hcnt : ((Finset.Icc 1 (x + 1)).filter (fun m => q ^ m ∣ n)).card = n.factorization q := by
      have hfeq : (Finset.Icc 1 (x + 1)).filter (fun m => q ^ m ∣ n) =
          Finset.Icc 1 (n.factorization q) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, hqp.pow_dvd_iff_le_factorization hn_pos.ne']
        omega
      rw [hfeq, Nat.card_Icc]; omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
  calc ∑ n ∈ S, Real.log (n : ℝ)
      = ∑ n ∈ S, ∑ q ∈ Pok, ∑ m ∈ Finset.Icc 1 (x + 1),
          if q ^ m ∣ n then Real.log (q : ℝ) else 0 := Finset.sum_congr rfl hlog_n
    _ = ∑ q ∈ Pok, ∑ m ∈ Finset.Icc 1 (x + 1), ∑ n ∈ S,
          if q ^ m ∣ n then Real.log (q : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ q ∈ Pok, ∑ m ∈ Finset.Icc 1 (x + 1),
          Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ) := by
        refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          hcard_mul q hq m (Finset.mem_Icc.mp hm).1, mul_comm]
    _ = ∑ q ∈ Pok, (Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q) A B : ℝ) +
          ∑ m ∈ Finset.Icc 2 (x + 1),
            Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hsplit : Finset.Icc 1 (x + 1) = insert 1 (Finset.Icc 2 (x + 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), pow_one]
    _ = _ := Finset.sum_add_distrib

private lemma log_factorial_ge {x : ℕ} (hx : 1 ≤ x) :
    (x : ℝ) * Real.log (x : ℝ) - (x : ℝ) ≤ Real.log (x.factorial : ℝ) := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hf : Real.log ((k + 1).factorial : ℝ) =
        Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hk1_pos.ne' (by positivity)]
    have hstep : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have halg : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left (halg ▸ hle) hk_pos.le
      rwa [mul_one_div_cancel hk_pos.ne'] at hmul
    rw [hf]; push_cast at hstep ⊢; linarith

private lemma bandAvoid_volterra_discrete_err :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x A B : ℕ), 2 ≤ x →
      |(GranvilleLumley.CRTInterchange.bandAvoidCount x A B : ℝ) * Real.log (x : ℝ) -
        ∑ q ∈ x.primesLE.filter (fun q => ¬ (A < q ∧ q ≤ B)),
          Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q) A B : ℝ)| ≤
        C * (x : ℝ) := by
  have hsum_err : Summable (fun n : ℕ => Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    have hp : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left 4
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => 4 * ((n : ℝ) ^ (-(3 / 2 : ℝ)))) hp ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnn : 0 ≤ Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
      div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    rw [Real.norm_of_nonneg hnn]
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
  let C₀ : ℝ := ∑' n : ℕ, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
  have hC₀_nn : 0 ≤ C₀ := tsum_nonneg fun k => by
    by_cases hk : 2 ≤ k
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    · interval_cases k <;> simp
  refine ⟨1 + C₀, by positivity, fun x A B hx => ?_⟩
  let M := ∏ q ∈ B.primesLE.filter (fun q => A < q), q
  let S := (Finset.Icc 1 x).filter (fun n => n.Coprime M)
  let Pok := x.primesLE.filter (fun q => ¬ (A < q ∧ q ≤ B))
  have hlog_gap : 0 ≤ (S.card : ℝ) * Real.log (x : ℝ) - ∑ n ∈ S, Real.log (n : ℝ) ∧
      (S.card : ℝ) * Real.log (x : ℝ) - ∑ n ∈ S, Real.log (n : ℝ) ≤ (x : ℝ) := by
    have hdiff_eq : (S.card : ℝ) * Real.log (x : ℝ) - ∑ n ∈ S, Real.log (n : ℝ) =
        ∑ n ∈ S, (Real.log (x : ℝ) - Real.log (n : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hdiff_eq]
    have hnn_term : ∀ n ∈ Finset.Icc 1 x, 0 ≤ Real.log (x : ℝ) - Real.log (n : ℝ) := fun n hn => by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hnx : (n : ℝ) ≤ x := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      linarith [Real.log_le_log hn_pos hnx]
    constructor
    · exact Finset.sum_nonneg fun n hn => hnn_term n (Finset.mem_filter.mp hn).1
    · have h1 : ∑ n ∈ S, (Real.log (x : ℝ) - Real.log (n : ℝ)) ≤
          ∑ n ∈ Finset.Icc 1 x, (Real.log (x : ℝ) - Real.log (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => hnn_term n hn
      have hfact : ∑ n ∈ Finset.Icc 1 x, Real.log (n : ℝ) = Real.log (x.factorial : ℝ) := by
        rw [← Real.log_prod fun n hn => by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : n ≠ 0)]
        congr 1
        have hprod : ∏ n ∈ Finset.Icc 1 x, n = x.factorial := by
          clear h1 hnn_term hdiff_eq S Pok M hx
          induction x with
          | zero => simp
          | succ k ih =>
            have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
        rw [← Nat.cast_prod, hprod]
      have hfull : ∑ n ∈ Finset.Icc 1 x, (Real.log (x : ℝ) - Real.log (n : ℝ)) =
          (x : ℝ) * Real.log (x : ℝ) - Real.log (x.factorial : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, hfact]
        simp
      linarith [log_factorial_ge (by omega : 1 ≤ x)]
  have hpp_nn : 0 ≤ ∑ q ∈ Pok, ∑ m ∈ Finset.Icc 2 (x + 1),
      Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ) :=
    Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.log_nonneg (by
        exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2.one_lt.le))
        (Nat.cast_nonneg _)
  have hpp_ub : ∑ q ∈ Pok, ∑ m ∈ Finset.Icc 2 (x + 1),
      Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ) ≤
      C₀ * (x : ℝ) := by
    have hinner : ∀ q ∈ Pok, ∑ m ∈ Finset.Icc 2 (x + 1),
        Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ) ≤
        (x : ℝ) * (Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
      intro q hq
      have hqp : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
      have hterm : ∀ m ∈ Finset.Icc 2 (x + 1),
          Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ) ≤
          (x : ℝ) * Real.log (q : ℝ) * ((1 : ℝ) / (q : ℝ)) ^ m := by
        intro m _
        have hba : (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ) ≤
            (x : ℝ) / (q : ℝ) ^ m := by
          have h1 : (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ) ≤ ((x / q ^ m : ℕ) : ℝ) := by
            exact_mod_cast bandAvoidCount_le (x / q ^ m) A B
          have h2 : ((x / q ^ m : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) ^ m := by
            rw [le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < q) m)]
            exact_mod_cast Nat.div_mul_le_self x (q ^ m)
          exact h1.trans h2
        have h3 := mul_le_mul_of_nonneg_left hba hlogq_nn
        have halg : Real.log (q : ℝ) * ((x : ℝ) / (q : ℝ) ^ m) =
            (x : ℝ) * Real.log (q : ℝ) * ((1 : ℝ) / (q : ℝ)) ^ m := by
          rw [one_div_pow]; ring
        linarith
      have hgeom : ∑ m ∈ Finset.Icc 2 (x + 1), ((1 : ℝ) / (q : ℝ)) ^ m ≤
          1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
        have hbij : ∑ m ∈ Finset.Icc 2 (x + 1), ((1 : ℝ) / (q : ℝ)) ^ m =
            ((1 : ℝ) / (q : ℝ)) ^ 2 * ∑ k ∈ Finset.range x, ((1 : ℝ) / (q : ℝ)) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun m _ => m - 2) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
          · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            refine ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm
            have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
            rw [← pow_add, show 2 + (m - 2) = m by omega]
        rw [hbij]
        have hr_ne : (1 : ℝ) / (q : ℝ) ≠ 1 := by
          have : (1 : ℝ) / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          exact this.ne
        rw [geom_sum_eq hr_ne]
        have h1r : 0 < 1 - (1 : ℝ) / (q : ℝ) := by
          rw [sub_pos, div_lt_one (by linarith)]; linarith
        have hsum_le : (((1 : ℝ) / (q : ℝ)) ^ x - 1) / ((1 : ℝ) / (q : ℝ) - 1) ≤
            1 / (1 - (1 : ℝ) / (q : ℝ)) := by
          rw [show ((1 : ℝ) / (q : ℝ)) ^ x - 1 = -(1 - ((1 : ℝ) / (q : ℝ)) ^ x) by ring,
            show (1 : ℝ) / (q : ℝ) - 1 = -(1 - (1 : ℝ) / (q : ℝ)) by ring, neg_div_neg_eq]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ)) x]) h1r.le
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / (q : ℝ)) ^ 2)
        have halg : ((1 : ℝ) / (q : ℝ)) ^ 2 * (1 / (1 - (1 : ℝ) / (q : ℝ))) =
            1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
          field_simp [(by linarith : (q : ℝ) ≠ 0), (by linarith : (q : ℝ) - 1 ≠ 0)]
        linarith
      calc ∑ m ∈ Finset.Icc 2 (x + 1),
              Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ)
          ≤ ∑ m ∈ Finset.Icc 2 (x + 1), (x : ℝ) * Real.log (q : ℝ) * ((1 : ℝ) / (q : ℝ)) ^ m :=
            Finset.sum_le_sum hterm
        _ = (x : ℝ) * Real.log (q : ℝ) * ∑ m ∈ Finset.Icc 2 (x + 1), ((1 : ℝ) / (q : ℝ)) ^ m := by
            rw [← Finset.mul_sum]
        _ ≤ (x : ℝ) * Real.log (q : ℝ) * (1 / ((q : ℝ) * ((q : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (x : ℝ) * (Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by ring
    calc ∑ q ∈ Pok, ∑ m ∈ Finset.Icc 2 (x + 1),
            Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q ^ m) A B : ℝ)
        ≤ ∑ q ∈ Pok, (x : ℝ) * (Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) :=
          Finset.sum_le_sum hinner
      _ = (x : ℝ) * ∑ q ∈ Pok, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ (x : ℝ) * C₀ := by
          refine mul_le_mul_of_nonneg_left (hsum_err.sum_le_tsum Pok fun k _ => ?_) (Nat.cast_nonneg x)
          by_cases hk : 2 ≤ k
          · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
            exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
          · interval_cases k <;> simp
      _ = C₀ * (x : ℝ) := mul_comm _ _
  have hid := sum_log_bandAvoid_eq x A B
  have hba_eq : GranvilleLumley.CRTInterchange.bandAvoidCount x A B = S.card :=
    GranvilleLumley.CRTInterchange.bandAvoidCount_def x A B
  rw [hba_eq, abs_le]
  constructor <;> linarith only [hlog_gap.1, hlog_gap.2, hpp_nn, hpp_ub, hid]

private lemma bandDensity_volterra_err :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : ℝ} {A_n B_n : ℕ} {u : ℝ},
      2 ≤ B → 0 ≤ u → 2 ≤ B ^ u →
      |u * bandDensity B A_n B_n u -
        (1 / Real.log B) *
          ∑ q ∈ (⌊B ^ u⌋₊).primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)),
            (Real.log (q : ℝ) / (q : ℝ)) *
              bandDensity B A_n B_n (u - Real.log (q : ℝ) / Real.log B)| ≤
        C / Real.log B := by
  obtain ⟨C_V, hCV_nn, hCV⟩ := bandAvoid_volterra_discrete_err
  refine ⟨C_V + Real.log 2, by positivity, fun {B A_n B_n u} hB _ hBu => ?_⟩
  have hB_pos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hBu_pos : 0 < B ^ u := by linarith
  let x : ℕ := ⌊B ^ u⌋₊
  have hx2 : 2 ≤ x := Nat.le_floor hBu
  have hx_le : (x : ℝ) ≤ B ^ u := Nat.floor_le hBu_pos.le
  have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hsum_eq :
      ∑ q ∈ x.primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)),
        (Real.log (q : ℝ) / (q : ℝ)) *
          bandDensity B A_n B_n (u - Real.log (q : ℝ) / Real.log B) =
      (1 / B ^ u) *
        ∑ q ∈ x.primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)),
          Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q) A_n B_n : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hrpow : B ^ (u - Real.log (q : ℝ) / Real.log B) = B ^ u / (q : ℝ) := by
      rw [Real.rpow_sub hB_pos, Real.rpow_def_of_pos hB_pos (Real.log (q : ℝ) / Real.log B),
        mul_div_cancel₀ _ hlogB_pos.ne', Real.exp_log hq_pos]
    have hfl : ⌊B ^ (u - Real.log (q : ℝ) / Real.log B)⌋₊ = x / q := by
      rw [hrpow, ← floor_div_nat_eq hBu_pos.le hqp.pos]
    unfold bandDensity
    rw [hfl, hrpow]
    field_simp [hBu_pos.ne', hq_pos.ne']
  rw [hsum_eq]
  have hlog_gap : 0 ≤ u * Real.log B - Real.log (x : ℝ) ∧
      u * Real.log B - Real.log (x : ℝ) ≤ Real.log 2 := by
    have h1 : Real.log (B ^ u) = u * Real.log B := Real.log_rpow hB_pos u
    have h2 : B ^ u / 2 ≤ (x : ℝ) := by linarith [Nat.lt_floor_add_one (B ^ u)]
    constructor
    · linarith [Real.log_le_log hx_pos hx_le, h1]
    · have := Real.log_le_log (by linarith) h2
      rw [Real.log_div hBu_pos.ne' (by norm_num), h1] at this; linarith
  have hdisc := hCV x A_n B_n hx2
  have hba_le : (GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) ≤ B ^ u :=
    (by exact_mod_cast bandAvoidCount_le x A_n B_n : _ ≤ (x : ℝ)).trans hx_le
  have hba_nn : (0 : ℝ) ≤ (GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) :=
    Nat.cast_nonneg _
  have hnum : |(GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) * (u * Real.log B) -
      ∑ q ∈ x.primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)),
        Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q) A_n B_n : ℝ)| ≤
      (C_V + Real.log 2) * B ^ u := by
    have hdiff_log : |(GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) * (u * Real.log B) -
        (GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) * Real.log (x : ℝ)| ≤
        Real.log 2 * B ^ u := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hba_nn, abs_of_nonneg hlog_gap.1]
      exact (mul_le_mul hba_le hlog_gap.2 hlog_gap.1 hBu_pos.le).trans_eq (mul_comm _ _)
    have htri := abs_sub_le
      ((GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) * (u * Real.log B))
      ((GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) * Real.log (x : ℝ))
      (∑ q ∈ x.primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)),
        Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q) A_n B_n : ℝ))
    have hCVx : C_V * (x : ℝ) ≤ C_V * B ^ u := mul_le_mul_of_nonneg_left hx_le hCV_nn
    linarith only [htri, hdiff_log, hdisc, hCVx]
  have hscale : u * bandDensity B A_n B_n u -
      (1 / Real.log B) * ((1 / B ^ u) *
        ∑ q ∈ x.primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)),
          Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q) A_n B_n : ℝ)) =
      ((GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) * (u * Real.log B) -
        ∑ q ∈ x.primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)),
          Real.log (q : ℝ) * (GranvilleLumley.CRTInterchange.bandAvoidCount (x / q) A_n B_n : ℝ)) /
        (B ^ u * Real.log B) := by
    unfold bandDensity
    field_simp [hBu_pos.ne', hlogB_pos.ne']; ring
  rw [hscale, abs_div, abs_of_pos (mul_pos hBu_pos hlogB_pos)]
  calc _ ≤ ((C_V + Real.log 2) * B ^ u) / (B ^ u * Real.log B) :=
        div_le_div_of_nonneg_right hnum (mul_pos hBu_pos hlogB_pos).le
    _ = (C_V + Real.log 2) / Real.log B := by field_simp [hBu_pos.ne', hlogB_pos.ne']

private lemma mertens_interval_diff {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hC₁ : ∀ x : ℝ, 2 ≤ x → |GranvilleLumley.MertensBand.mertensFirst x - Real.log x| ≤ C₁)
    {B s₁ s₂ : ℝ} (hB : 2 ≤ B) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    |(∑ q ∈ (⌊B ^ s₂⌋₊).primesLE.filter (fun q => ⌊B ^ s₁⌋₊ < q), Real.log (q : ℝ) / (q : ℝ)) -
      (s₂ - s₁) * Real.log B| ≤ 2 * C₁ + 2 * Real.log 2 := by
  have hB_pos : 0 < B := by linarith
  have h1 : ∀ s : ℝ, 0 ≤ s →
      |GranvilleLumley.MertensBand.mertensFirst (B ^ s) - s * Real.log B| ≤ C₁ + Real.log 2 := by
    intro s hs0
    by_cases h2 : 2 ≤ B ^ s
    · have hm := hC₁ (B ^ s) h2
      rw [Real.log_rpow hB_pos s] at hm
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    · push Not at h2
      have hfl : ⌊B ^ s⌋₊ ≤ 1 := Nat.lt_succ_iff.mp ((Nat.floor_lt (Real.rpow_nonneg hB_pos.le s)).mpr h2)
      have hm0 : GranvilleLumley.MertensBand.mertensFirst (B ^ s) = 0 := by
        rw [GranvilleLumley.MertensBand.mertensFirst_def]
        have hemp : (⌊B ^ s⌋₊).primesLE = ∅ := by
          ext q; simp only [Nat.mem_primesLE, Finset.notMem_empty, iff_false]
          rintro ⟨hle, hqp⟩; have := hqp.two_le; omega
        rw [hemp, Finset.sum_empty]
      rw [hm0, zero_sub, abs_neg]
      have hlog_ge : 0 ≤ s * Real.log B := mul_nonneg hs0 (Real.log_nonneg (by linarith))
      have hlog_le : s * Real.log B ≤ Real.log 2 := by
        rw [← Real.log_rpow hB_pos s]
        exact Real.log_le_log (Real.rpow_pos_of_pos hB_pos s) h2.le
      rw [abs_of_nonneg hlog_ge]
      linarith only [hC₁_nn, hlog_le]
  have hsub_eq :
      ∑ q ∈ (⌊B ^ s₂⌋₊).primesLE.filter (fun q => ⌊B ^ s₁⌋₊ < q), Real.log (q : ℝ) / (q : ℝ) =
      GranvilleLumley.MertensBand.mertensFirst (B ^ s₂) -
      GranvilleLumley.MertensBand.mertensFirst (B ^ s₁) := by
    rw [GranvilleLumley.MertensBand.mertensFirst_def, GranvilleLumley.MertensBand.mertensFirst_def]
    have hmono : ⌊B ^ s₁⌋₊ ≤ ⌊B ^ s₂⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hs)
    have hsplit : (⌊B ^ s₂⌋₊).primesLE =
        (⌊B ^ s₁⌋₊).primesLE ∪ (⌊B ^ s₂⌋₊).primesLE.filter (fun q => ⌊B ^ s₁⌋₊ < q) := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨hle, hqp⟩
        by_cases h : ⌊B ^ s₁⌋₊ < q
        · exact Or.inr ⟨⟨hle, hqp⟩, h⟩
        · exact Or.inl ⟨by omega, hqp⟩
      · rintro (⟨hle, hqp⟩ | ⟨⟨hle, hqp⟩, _⟩) <;> exact ⟨by omega, hqp⟩
    have hdisj : Disjoint (⌊B ^ s₁⌋₊).primesLE
        ((⌊B ^ s₂⌋₊).primesLE.filter (fun q => ⌊B ^ s₁⌋₊ < q)) :=
      Finset.disjoint_left.mpr fun q h1 h2 => by
        have := (Nat.mem_primesLE.mp h1).1
        have := (Finset.mem_filter.mp h2).2
        omega
    have hadd : ∑ q ∈ (⌊B ^ s₂⌋₊).primesLE, Real.log (q : ℝ) / (q : ℝ) =
        (∑ q ∈ (⌊B ^ s₁⌋₊).primesLE, Real.log (q : ℝ) / (q : ℝ)) +
        ∑ q ∈ (⌊B ^ s₂⌋₊).primesLE.filter (fun q => ⌊B ^ s₁⌋₊ < q), Real.log (q : ℝ) / (q : ℝ) := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj
    linarith only [hadd]
  rw [hsub_eq]
  have ha := abs_le.mp (h1 s₁ hs₁)
  have hb := abs_le.mp (h1 s₂ (hs₁.trans hs))
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

private lemma prime_interval_sum_approx {A Umax : ℝ} (P : VolterraProfile A Umax)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hC₁ : ∀ x : ℝ, 2 ≤ x → |GranvilleLumley.MertensBand.mertensFirst x - Real.log x| ≤ C₁)
    {B t₁ t₂ u : ℝ} (hB : 2 ≤ B) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (htu : t₂ ≤ u) (hu : u ≤ Umax)
    {N : ℕ} (hN : 1 ≤ N) :
    |(1 / Real.log B) *
        ∑ q ∈ (⌊B ^ t₂⌋₊).primesLE.filter (fun q => ⌊B ^ t₁⌋₊ < q),
          (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) -
      (P.anti (u - t₁) - P.anti (u - t₂))| ≤
      2 * P.lip * (t₂ - t₁) ^ 2 / (N : ℝ) +
      ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (t₂ - t₁))) / Real.log B := by
  have hB_pos : 0 < B := by linarith only [hB]
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith only [hB])
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let h : ℝ := (t₂ - t₁) / (N : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg (by linarith only [ht]) hN_pos.le
  let s : ℕ → ℝ := fun i => t₁ + (i : ℝ) * h
  have hs_0 : s 0 = t₁ := by simp [s]
  have hs_N : s N = t₂ := by simp only [s, h]; field_simp [hN_pos.ne']; ring
  have hs_step : ∀ i : ℕ, s (i + 1) - s i = h := fun i => by simp only [s]; push_cast; ring
  have hs_mono : ∀ i ≤ N, t₁ ≤ s i ∧ s i ≤ t₂ := fun i hi => by
    have hi_r : (i : ℝ) ≤ N := by exact_mod_cast hi
    constructor
    · simp only [s]; nlinarith only [Nat.cast_nonneg (α := ℝ) i, hh_nn]
    · simp only [s, h]
      have h1 : (i : ℝ) * ((t₂ - t₁) / (N : ℝ)) ≤ (N : ℝ) * ((t₂ - t₁) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hi_r hh_nn
      have h2 : (N : ℝ) * ((t₂ - t₁) / (N : ℝ)) = t₂ - t₁ := mul_div_cancel₀ _ hN_pos.ne'
      linarith only [h1, h2]
  let bin : ℕ → Finset ℕ := fun i => (⌊B ^ (s (i + 1))⌋₊).primesLE.filter (fun q => ⌊B ^ (s i)⌋₊ < q)
  have hpart :
      ∑ q ∈ (⌊B ^ t₂⌋₊).primesLE.filter (fun q => ⌊B ^ t₁⌋₊ < q),
        (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) =
      ∑ i ∈ Finset.range N, ∑ q ∈ bin i,
        (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) := by
    have haux : ∀ k ≤ N,
        ∑ q ∈ (⌊B ^ (s k)⌋₊).primesLE.filter (fun q => ⌊B ^ t₁⌋₊ < q),
          (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) =
        ∑ i ∈ Finset.range k, ∑ q ∈ bin i,
          (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) := by
      intro k hk
      induction k with
      | zero =>
        rw [hs_0, Finset.range_zero, Finset.sum_empty]
        have hemp : (⌊B ^ t₁⌋₊).primesLE.filter (fun q => ⌊B ^ t₁⌋₊ < q) = ∅ := by
          ext q; simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        have hle1 : ⌊B ^ t₁⌋₊ ≤ ⌊B ^ (s k)⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hB]) (hs_mono k (by omega)).1)
        have hle2 : ⌊B ^ (s k)⌋₊ ≤ ⌊B ^ (s (k + 1))⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hB]) (by linarith only [hs_step k, hh_nn]))
        have hun : (⌊B ^ (s (k + 1))⌋₊).primesLE.filter (fun q => ⌊B ^ t₁⌋₊ < q) =
            (⌊B ^ (s k)⌋₊).primesLE.filter (fun q => ⌊B ^ t₁⌋₊ < q) ∪ bin k := by
          ext q; simp only [bin, Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE]
          constructor
          · rintro ⟨⟨hle, hqp⟩, hgt⟩
            by_cases hq : ⌊B ^ (s k)⌋₊ < q
            · exact Or.inr ⟨⟨hle, hqp⟩, hq⟩
            · exact Or.inl ⟨⟨by omega, hqp⟩, hgt⟩
          · rintro (⟨⟨hle, hqp⟩, hgt⟩ | ⟨⟨hle, hqp⟩, hgt⟩) <;> exact ⟨⟨by omega, hqp⟩, by omega⟩
        have hdisj : Disjoint ((⌊B ^ (s k)⌋₊).primesLE.filter (fun q => ⌊B ^ t₁⌋₊ < q)) (bin k) :=
          Finset.disjoint_left.mpr fun q h1 h2 => by
            have := (Nat.mem_primesLE.mp (Finset.mem_filter.mp h1).1).1
            have := (Finset.mem_filter.mp h2).2
            omega
        rw [hun, Finset.sum_union hdisj]
    simpa [hs_N] using haux N le_rfl
  have htel : P.anti (u - t₁) - P.anti (u - t₂) =
      ∑ i ∈ Finset.range N, (P.anti (u - s i) - P.anti (u - s (i + 1))) := by
    have haux : ∀ k : ℕ, ∑ i ∈ Finset.range k, (P.anti (u - s i) - P.anti (u - s (i + 1))) =
        P.anti (u - s 0) - P.anti (u - s k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [haux N, hs_0, hs_N]
  rw [hpart, Finset.mul_sum, htel, ← Finset.sum_sub_distrib]
  have hbin : ∀ i ∈ Finset.range N,
      |(1 / Real.log B) * ∑ q ∈ bin i,
          (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) -
        (P.anti (u - s i) - P.anti (u - s (i + 1)))| ≤
      2 * P.lip * h ^ 2 + (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (t₂ - t₁)) / Real.log B := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hsi := hs_mono i (by omega)
    have hsi1 := hs_mono (i + 1) (by omega)
    have hstep_i := hs_step i
    have hwi : |(∑ q ∈ bin i, Real.log (q : ℝ) / (q : ℝ)) - h * Real.log B| ≤
        2 * C₁ + 2 * Real.log 2 := by
      simpa [bin, hstep_i] using mertens_interval_diff hC₁_nn hC₁ (s₁ := s i) (s₂ := s (i + 1)) hB
        (ht₁.trans hsi.1) (by linarith only [hstep_i, hh_nn])
    let W : ℝ := (1 / Real.log B) * ∑ q ∈ bin i, Real.log (q : ℝ) / (q : ℝ)
    have hW_err : |W - h| ≤ (2 * C₁ + 2 * Real.log 2) / Real.log B := by
      have heq : W - h = ((∑ q ∈ bin i, Real.log (q : ℝ) / (q : ℝ)) - h * Real.log B) / Real.log B := by
        simp only [W]; field_simp [hlogB_pos.ne']
      rw [heq, abs_div, abs_of_pos hlogB_pos]
      exact div_le_div_of_nonneg_right hwi hlogB_pos.le
    have hA : |(1 / Real.log B) * ∑ q ∈ bin i,
          (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) -
        W * P.val (u - s (i + 1))| ≤ P.lip * h * W := by
      have heq : (1 / Real.log B) * ∑ q ∈ bin i,
            (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) -
          W * P.val (u - s (i + 1)) =
          (1 / Real.log B) * ∑ q ∈ bin i,
            (Real.log (q : ℝ) / (q : ℝ)) *
              (P.val (u - Real.log (q : ℝ) / Real.log B) - P.val (u - s (i + 1))) := by
        simp only [W, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.log B)]
      calc (1 / Real.log B) * |∑ q ∈ bin i,
              (Real.log (q : ℝ) / (q : ℝ)) *
                (P.val (u - Real.log (q : ℝ) / Real.log B) - P.val (u - s (i + 1)))|
          ≤ (1 / Real.log B) * ∑ q ∈ bin i,
              |(Real.log (q : ℝ) / (q : ℝ)) *
                (P.val (u - Real.log (q : ℝ) / Real.log B) - P.val (u - s (i + 1)))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / Real.log B) * ∑ q ∈ bin i, (Real.log (q : ℝ) / (q : ℝ)) * (P.lip * h) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) (by positivity)
            have hqm := Finset.mem_filter.mp hq
            have hqp : q.Prime := (Nat.mem_primesLE.mp hqm.1).2
            have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
            have hq_ge : B ^ (s i) ≤ (q : ℝ) := by
              have h1 : B ^ (s i) < (⌊B ^ (s i)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
              have h2 : (⌊B ^ (s i)⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hqm.2
              linarith only [h1, h2]
            have hq_le : (q : ℝ) ≤ B ^ (s (i + 1)) :=
              (by exact_mod_cast (Nat.mem_primesLE.mp hqm.1).1 : (q : ℝ) ≤ (⌊B ^ (s (i + 1))⌋₊ : ℝ)).trans
                (Nat.floor_le (Real.rpow_nonneg hB_pos.le _))
            have htq_ge : s i ≤ Real.log (q : ℝ) / Real.log B := by
              rw [le_div_iff₀ hlogB_pos, ← Real.log_rpow hB_pos]
              exact Real.log_le_log (Real.rpow_pos_of_pos hB_pos _) hq_ge
            have htq_le : Real.log (q : ℝ) / Real.log B ≤ s (i + 1) := by
              rw [div_le_iff₀ hlogB_pos, ← Real.log_rpow hB_pos]
              exact Real.log_le_log hq_pos hq_le
            have hlip := P.val_lip (u - Real.log (q : ℝ) / Real.log B) (u - s (i + 1))
              (by linarith only [htq_le, hsi1.2, htu]) (by linarith only [htq_ge, hsi.1, ht₁, hu])
              (by linarith only [hsi1.2, htu]) (by linarith only [hsi1.1, ht₁, hu])
            have habs_t : |(u - Real.log (q : ℝ) / Real.log B) - (u - s (i + 1))| ≤ h := by
              rw [abs_le]; constructor <;> linarith only [htq_ge, htq_le, hstep_i, hh_nn]
            have hq_wt_nn : 0 ≤ Real.log (q : ℝ) / (q : ℝ) :=
              div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)) hq_pos.le
            rw [abs_mul, abs_of_nonneg hq_wt_nn]
            exact mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left habs_t P.lip_nonneg)) hq_wt_nn
        _ = P.lip * h * W := by rw [← Finset.sum_mul]; simp only [W]; ring
    have hB_err : |W * P.val (u - s (i + 1)) - h * P.val (u - s (i + 1))| ≤
        P.bound * ((2 * C₁ + 2 * Real.log 2) / Real.log B) := by
      rw [← sub_mul, abs_mul]
      have hvb := P.val_bound (u - s (i + 1)) (by linarith only [hsi1.2, htu]) (by linarith only [hsi1.1, ht₁, hu])
      exact (mul_le_mul hW_err hvb (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    have hC_err : |P.anti (u - s i) - P.anti (u - s (i + 1)) - h * P.val (u - s (i + 1))| ≤
        P.lip * h ^ 2 := by
      have ha := P.anti_approx (u - s (i + 1)) (u - s i)
        (by linarith only [hsi1.2, htu]) (by linarith only [hstep_i, hh_nn]) (by linarith only [hsi.1, ht₁, hu])
      have hsub : (u - s i) - (u - s (i + 1)) = h := by linarith only [hstep_i]
      rwa [hsub] at ha
    have hW_ub : W ≤ h + (2 * C₁ + 2 * Real.log 2) / Real.log B := by linarith only [(abs_le.mp hW_err).2]
    have hh_le : h ≤ t₂ - t₁ := by simp only [h]; exact div_le_self (by linarith only [ht]) (by exact_mod_cast hN)
    have hA2 : P.lip * h * W ≤ P.lip * h ^ 2 +
        P.lip * (t₂ - t₁) * ((2 * C₁ + 2 * Real.log 2) / Real.log B) := by
      have h1 : P.lip * h * W ≤ P.lip * h * (h + (2 * C₁ + 2 * Real.log 2) / Real.log B) :=
        mul_le_mul_of_nonneg_left hW_ub (mul_nonneg P.lip_nonneg hh_nn)
      have h2 : P.lip * h * ((2 * C₁ + 2 * Real.log 2) / Real.log B) ≤
          P.lip * (t₂ - t₁) * ((2 * C₁ + 2 * Real.log 2) / Real.log B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le P.lip_nonneg) (by positivity)
      linarith only [h1, h2]
    have htri1 := abs_sub_le
      ((1 / Real.log B) * ∑ q ∈ bin i,
        (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B))
      (W * P.val (u - s (i + 1))) (h * P.val (u - s (i + 1)))
    have htri2 := abs_sub_le
      ((1 / Real.log B) * ∑ q ∈ bin i,
        (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B))
      (h * P.val (u - s (i + 1))) (P.anti (u - s i) - P.anti (u - s (i + 1)))
    rw [abs_sub_comm (h * P.val (u - s (i + 1))) (P.anti (u - s i) - P.anti (u - s (i + 1)))] at htri2
    have hcomb : P.bound * ((2 * C₁ + 2 * Real.log 2) / Real.log B) +
        P.lip * (t₂ - t₁) * ((2 * C₁ + 2 * Real.log 2) / Real.log B) =
        (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (t₂ - t₁)) / Real.log B := by ring
    linarith only [htri1, htri2, hA, hA2, hB_err, hC_err, hcomb]
  calc |∑ i ∈ Finset.range N, ((1 / Real.log B) * ∑ q ∈ bin i,
          (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) -
        (P.anti (u - s i) - P.anti (u - s (i + 1))))|
      ≤ ∑ i ∈ Finset.range N, |(1 / Real.log B) * ∑ q ∈ bin i,
          (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) -
        (P.anti (u - s i) - P.anti (u - s (i + 1)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N,
          (2 * P.lip * h ^ 2 + (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (t₂ - t₁)) / Real.log B) :=
        Finset.sum_le_sum hbin
    _ = (N : ℝ) * (2 * P.lip * h ^ 2 +
          (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (t₂ - t₁)) / Real.log B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 2 * P.lip * (t₂ - t₁) ^ 2 / (N : ℝ) +
          ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (t₂ - t₁))) / Real.log B := by
        simp only [h]; field_simp [hN_pos.ne', hlogB_pos.ne']

private lemma anti_lip {A Umax : ℝ} (P : VolterraProfile A Umax) {a b : ℝ}
    (ha0 : 0 ≤ a) (haU : a ≤ Umax) (hb0 : 0 ≤ b) (hbU : b ≤ Umax) :
    |P.anti b - P.anti a| ≤ (P.bound + P.lip * Umax) * |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (P.anti b), abs_sub_comm b]
    exact this hb0 hbU ha0 haU (le_of_not_ge hab)
  have h1 := P.anti_approx a b ha0 hab hbU
  have hvb := P.val_bound a ha0 haU
  have hba_nn : 0 ≤ b - a := by linarith only [hab]
  have hba_le : b - a ≤ Umax := by linarith only [ha0, hbU]
  rw [abs_of_nonneg hba_nn]
  have h2 : |(b - a) * P.val a| ≤ P.bound * (b - a) := by
    rw [abs_mul, abs_of_nonneg hba_nn]
    exact (mul_le_mul_of_nonneg_left hvb hba_nn).trans_eq (mul_comm _ _)
  have h3 : P.lip * (b - a) ^ 2 ≤ P.lip * Umax * (b - a) := by
    have : (b - a) ^ 2 ≤ Umax * (b - a) := by nlinarith only [hba_nn, hba_le]
    nlinarith only [this, P.lip_nonneg]
  have htri := abs_sub_le (P.anti b - P.anti a) ((b - a) * P.val a) 0
  rw [sub_zero, sub_zero] at htri
  linarith only [htri, h1, h2, h3,
    show (P.bound + P.lip * Umax) * (b - a) = P.bound * (b - a) + P.lip * Umax * (b - a) by ring]

private lemma bandDensity_base_lower {A τ B : ℝ} {A_n B_n : ℕ}
    (_hA0 : 0 < A) (hτ : 0 < τ) (hB2 : 2 ≤ B) (hAk2 : 2 ≤ A_n)
    {K_R : ℝ} (_hKR_nn : 0 ≤ K_R)
    (hKR : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b →
      |GranvilleLumley.MertensBand.bandRecipSum a b - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤
        K_R / Real.log (a : ℝ))
    {u : ℝ} (huA : u ≤ A) (hBu : 2 / τ ≤ B ^ u)
    (_hlogA_ge : (A / 2) * Real.log B ≤ Real.log (A_n : ℝ))
    (hgap : (A * Real.log B - Real.log (A_n : ℝ)) / Real.log (A_n : ℝ) ≤ τ / 4)
    (hKR_bd : K_R / Real.log (A_n : ℝ) ≤ τ / 4) :
    1 - τ ≤ bandDensity B A_n B_n u := by
  have hB_pos : 0 < B := by linarith only [hB2]
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith only [hB2])
  have hBu_pos : 0 < B ^ u := lt_of_lt_of_le (div_pos (by norm_num) hτ) hBu
  let x := ⌊B ^ u⌋₊
  let M := ∏ q ∈ B_n.primesLE.filter (fun q => A_n < q), q
  have hfail : ((Finset.Icc 1 x).filter (fun n => ¬ n.Coprime M)).card ≤
      ∑ q ∈ x.primesLE.filter (fun q => A_n < q), x / q := by
    have hsub_u : (Finset.Icc 1 x).filter (fun n => ¬ n.Coprime M) ⊆
        (x.primesLE.filter (fun q => A_n < q)).biUnion (fun q => (Finset.Icc 1 x).filter (fun n => q ∣ n)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hn.2
      have hqn : q ∣ n := hqd.trans (Nat.gcd_dvd_left n M)
      have hqM : q ∣ M := hqd.trans (Nat.gcd_dvd_right n M)
      obtain ⟨r, hr, hqr⟩ := hqp.prime.exists_mem_finset_dvd hqM
      have hrp : r.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hr).1).2
      have heq : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
      subst heq
      refine Finset.mem_biUnion.mpr ⟨q, ?_, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, hqn⟩⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd hn.1.1 hqn).trans hn.1.2, hqp⟩, (Finset.mem_filter.mp hr).2⟩
    calc ((Finset.Icc 1 x).filter (fun n => ¬ n.Coprime M)).card
        ≤ ∑ q ∈ x.primesLE.filter (fun q => A_n < q), ((Finset.Icc 1 x).filter (fun n => q ∣ n)).card :=
          (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
      _ = ∑ q ∈ x.primesLE.filter (fun q => A_n < q), x / q := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq_pos : 0 < q := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2.pos
          rw [← show (Finset.Icc 1 (x / q)).card = x / q by simp [Nat.card_Icc]]
          refine Finset.card_bij (fun n _ => n / q) ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hq_pos, Nat.div_le_div_right hn.1.2⟩
          · intro n₁ hn₁ n₂ hn₂ heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
          · intro m hm; simp only [Finset.mem_Icc] at hm
            refine ⟨q * m, ?_, Nat.mul_div_cancel_left m hq_pos⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨Nat.mul_pos hq_pos hm.1,
              (Nat.mul_le_mul_left q hm.2).trans (Nat.mul_div_le x q)⟩, dvd_mul_right q m⟩
  have hsplit_x : GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n +
      ((Finset.Icc 1 x).filter (fun n => ¬ n.Coprime M)).card = x := by
    rw [GranvilleLumley.CRTInterchange.bandAvoidCount_def]
    have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 x) (p := fun n => n.Coprime M)
    simpa [Nat.card_Icc] using this
  have hrecip_le : GranvilleLumley.MertensBand.bandRecipSum A_n x ≤ τ / 2 := by
    by_cases hAx : A_n ≤ x
    · have hkb := (abs_le.mp (hKR hAk2 hAx)).2
      have hlogA_pos : 0 < Real.log (A_n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A_n))
      have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
      have hlogx_le : Real.log (x : ℝ) ≤ A * Real.log B := by
        have h1 : (x : ℝ) ≤ B ^ A := (Nat.floor_le hBu_pos.le).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hB2]) huA)
        exact (Real.log_le_log hx_pos h1).trans_eq (Real.log_rpow hB_pos A)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlogx_pos hlogA_pos)
      have h2 : Real.log (x : ℝ) / Real.log (A_n : ℝ) - 1 ≤
          (A * Real.log B - Real.log (A_n : ℝ)) / Real.log (A_n : ℝ) := by
        have hdiv : Real.log (x : ℝ) / Real.log (A_n : ℝ) ≤ (A * Real.log B) / Real.log (A_n : ℝ) :=
          div_le_div_of_nonneg_right hlogx_le hlogA_pos.le
        have halg : (A * Real.log B) / Real.log (A_n : ℝ) - 1 =
            (A * Real.log B - Real.log (A_n : ℝ)) / Real.log (A_n : ℝ) := by
          field_simp [hlogA_pos.ne']
        linarith only [hdiv, halg]
      linarith only [hkb, h1, h2, hgap, hKR_bd]
    · rw [GranvilleLumley.MertensBand.bandRecipSum_def]
      have hemp : x.primesLE.filter (fun q => A_n < q) = ∅ := by
        ext q; simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]; positivity
  have hfail_r : (((Finset.Icc 1 x).filter (fun n => ¬ n.Coprime M)).card : ℝ) ≤
      B ^ u * GranvilleLumley.MertensBand.bandRecipSum A_n x := by
    have h1 : (((Finset.Icc 1 x).filter (fun n => ¬ n.Coprime M)).card : ℝ) ≤
        ∑ q ∈ x.primesLE.filter (fun q => A_n < q), ((x / q : ℕ) : ℝ) := by exact_mod_cast hfail
    refine h1.trans ?_
    rw [GranvilleLumley.MertensBand.bandRecipSum_def]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2.pos
    have hdiv : ((x / q : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]; exact_mod_cast Nat.div_mul_le_self x q
    calc ((x / q : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) := hdiv
      _ ≤ B ^ u / (q : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hBu_pos.le) hq_pos.le
      _ = B ^ u * (1 / (q : ℝ)) := by ring
  have hba_r : B ^ u - 1 - B ^ u * (τ / 2) ≤ (GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) := by
    have hsp : (GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) +
        (((Finset.Icc 1 x).filter (fun n => ¬ n.Coprime M)).card : ℝ) = (x : ℝ) := by exact_mod_cast hsplit_x
    have hfl : B ^ u - 1 ≤ (x : ℝ) := by linarith only [Nat.lt_floor_add_one (B ^ u)]
    have hfr2 : B ^ u * GranvilleLumley.MertensBand.bandRecipSum A_n x ≤ B ^ u * (τ / 2) :=
      mul_le_mul_of_nonneg_left hrecip_le hBu_pos.le
    linarith only [hsp, hfl, hfail_r, hfr2]
  have h1Bu : 1 / B ^ u ≤ τ / 2 := by
    rw [div_le_iff₀ hBu_pos]
    have h1 := mul_le_mul_of_nonneg_left hBu (by positivity : (0 : ℝ) ≤ τ / 2)
    have h2 : τ / 2 * (2 / τ) = 1 := by field_simp [hτ.ne']
    linarith only [h1, h2]
  unfold bandDensity
  have hdiv_lb : 1 - 1 / B ^ u - τ / 2 ≤
      (GranvilleLumley.CRTInterchange.bandAvoidCount x A_n B_n : ℝ) / B ^ u := by
    rw [le_div_iff₀ hBu_pos]
    have halg : (1 - 1 / B ^ u - τ / 2) * B ^ u = B ^ u - 1 - B ^ u * (τ / 2) := by
      field_simp [hBu_pos.ne']
    linarith only [halg, hba_r]
  linarith only [hdiv_lb, h1Bu]

private lemma prime_bandOp_approx {A Umax : ℝ} (P : VolterraProfile A Umax)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hC₁ : ∀ x : ℝ, 2 ≤ x → |GranvilleLumley.MertensBand.mertensFirst x - Real.log x| ≤ C₁)
    {B_n A_n : ℕ} {a_k u : ℝ} {N : ℕ}
    (hB2 : 2 ≤ (B_n : ℝ)) (hA0 : 0 < A) (ha_pos : 0 < a_k) (huA : A ≤ u) (huU : u ≤ Umax)
    (hN1 : 1 ≤ N) (hBa : (B_n : ℝ) ^ a_k = (A_n : ℝ)) (hAB : A_n ≤ B_n) :
    |(1 / Real.log (B_n : ℝ)) *
        ∑ q ∈ (⌊(B_n : ℝ) ^ u⌋₊).primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)),
          (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log (B_n : ℝ)) -
      bandOp A P.anti u| ≤
      4 * P.lip * Umax ^ 2 / (N : ℝ) +
      2 * ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * Umax)) / Real.log (B_n : ℝ) +
      (P.bound + P.lip * Umax) * |a_k - A| := by
  let B : ℝ := (B_n : ℝ)
  have hB_pos : 0 < B := by linarith only [hB2]
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith only [hB2])
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  let x := ⌊B ^ u⌋₊
  let I1 := (⌊B ^ (min u a_k)⌋₊).primesLE.filter (fun q => ⌊B ^ (0 : ℝ)⌋₊ < q)
  let I2 := (⌊B ^ u⌋₊).primesLE.filter (fun q => ⌊B ^ (min u 1)⌋₊ < q)
  have hfl0 : ⌊B ^ (0 : ℝ)⌋₊ = 1 := by simp
  have hfl_a : ⌊B ^ (min u a_k)⌋₊ = min x A_n := by
    by_cases h : u ≤ a_k
    · rw [min_eq_left h]
      have hle : B ^ u ≤ (A_n : ℝ) := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hB2]) h).trans_eq hBa
      exact (min_eq_left (Nat.floor_le_of_le hle)).symm
    · push Not at h
      rw [min_eq_right h.le, hBa, Nat.floor_natCast]
      have hle : (A_n : ℝ) ≤ B ^ u := hBa ▸ Real.rpow_le_rpow_of_exponent_le (by linarith only [hB2]) h.le
      exact (min_eq_right (Nat.le_floor hle)).symm
  have hfl_b : ⌊B ^ (min u 1)⌋₊ = min x B_n := by
    by_cases h : u ≤ 1
    · rw [min_eq_left h]
      have hle : B ^ u ≤ (B_n : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hB2] : (1 : ℝ) ≤ B) h
      exact (min_eq_left (Nat.floor_le_of_le hle)).symm
    · push Not at h
      rw [min_eq_right h.le, Real.rpow_one, Nat.floor_natCast]
      have hle : (B_n : ℝ) ≤ B ^ u := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hB2] : (1 : ℝ) ≤ B) h.le
      exact (min_eq_right (Nat.le_floor hle)).symm
  have hset_eq : x.primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)) = I1 ∪ I2 := by
    ext q
    simp only [I1, I2, hfl0, hfl_a, hfl_b, Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE,
      le_min_iff, min_lt_iff]
    constructor
    · rintro ⟨⟨hqx, hqp⟩, hnot⟩
      have hq2 := hqp.two_le
      by_cases h1 : q ≤ A_n
      · exact Or.inl ⟨⟨⟨hqx, h1⟩, hqp⟩, by omega⟩
      · have hqB : B_n < q := by
          by_cases hB : q ≤ B_n
          · exact absurd ⟨by omega, hB⟩ hnot
          · omega
        exact Or.inr ⟨⟨hqx, hqp⟩, Or.inr hqB⟩
    · rintro (⟨⟨⟨hqx, hqA⟩, hqp⟩, _⟩ | ⟨⟨hqx, hqp⟩, hgt⟩)
      · exact ⟨⟨hqx, hqp⟩, fun h => by omega⟩
      · rcases hgt with hgx | hgB <;> exact ⟨⟨hqx, hqp⟩, fun h => by omega⟩
  have hdisj12 : Disjoint I1 I2 := Finset.disjoint_left.mpr fun q h1 h2 => by
    simp only [I1, I2, hfl_a, hfl_b, Finset.mem_filter, Nat.mem_primesLE, le_min_iff, min_lt_iff] at h1 h2
    rcases h2.2 with hgx | hgB <;> omega
  rw [hset_eq, Finset.sum_union hdisj12, mul_add]
  have hI1 := prime_interval_sum_approx P hC₁_nn hC₁ hB2 le_rfl
    (le_min (hA0.le.trans huA) ha_pos.le) (min_le_left _ _) huU hN1
  have hI2 := prime_interval_sum_approx P hC₁_nn hC₁ hB2
    (le_min (hA0.le.trans huA) zero_le_one) (min_le_left _ _) le_rfl huU hN1
  have hsub1 : u - min u a_k = max 0 (u - a_k) := by
    by_cases h : u ≤ a_k
    · rw [min_eq_left h, sub_self, max_eq_left (by linarith only [h])]
    · push Not at h; rw [min_eq_right h.le, max_eq_right (by linarith only [h])]
  have hsub2 : u - min u 1 = max 0 (u - 1) := by
    by_cases h : u ≤ 1
    · rw [min_eq_left h, sub_self, max_eq_left (by linarith only [h])]
    · push Not at h; rw [min_eq_right h.le, max_eq_right (by linarith only [h])]
  have hop_diff : |(P.anti (u - 0) - P.anti (u - min u a_k) + (P.anti (u - min u 1) - P.anti (u - u))) -
      bandOp A P.anti u| ≤ (P.bound + P.lip * Umax) * |a_k - A| := by
    simp only [sub_zero, sub_self, P.anti_zero, bandOp, hsub1, hsub2]
    have heq : (P.anti u - P.anti (max 0 (u - a_k)) + P.anti (max 0 (u - 1))) -
        (P.anti u - P.anti (max 0 (u - A)) + P.anti (max 0 (u - 1))) =
        P.anti (max 0 (u - A)) - P.anti (max 0 (u - a_k)) := by ring
    rw [heq]
    have hlip_a := anti_lip P (le_max_left 0 (u - a_k))
      (max_le (by linarith only [hA0, huA, huU]) (by linarith only [ha_pos, huU]))
      (le_max_left 0 (u - A))
      (max_le (by linarith only [hA0, huA, huU]) (by linarith only [hA0, huU]))
    have hmax_d : |max 0 (u - A) - max 0 (u - a_k)| ≤ |a_k - A| := by
      rw [max_comm 0 (u - A), max_comm 0 (u - a_k)]
      have h1 := abs_max_sub_max_le_abs (u - A) (u - a_k) 0
      simpa [show (u - A) - (u - a_k) = a_k - A by ring] using h1
    have hUmax_nn : 0 ≤ Umax := by linarith only [hA0, huA, huU]
    exact hlip_a.trans (mul_le_mul_of_nonneg_left hmax_d (by have := P.bound_nonneg; have := P.lip_nonneg; positivity))
  have hd1_nn : 0 ≤ min u a_k - 0 := by linarith only [le_min (hA0.le.trans huA) ha_pos.le]
  have hd1_le : min u a_k - 0 ≤ Umax := by linarith only [min_le_left u a_k, huU]
  have hd2_nn : 0 ≤ u - min u 1 := by linarith only [min_le_left u 1]
  have hd2_le : u - min u 1 ≤ Umax := by linarith only [le_min (hA0.le.trans huA) zero_le_one, huU]
  have hE1 : 2 * P.lip * (min u a_k - 0) ^ 2 / (N : ℝ) + 2 * P.lip * (u - min u 1) ^ 2 / (N : ℝ) ≤
      4 * P.lip * Umax ^ 2 / (N : ℝ) := by
    have hs1 : (min u a_k - 0) ^ 2 ≤ Umax ^ 2 := by nlinarith only [hd1_nn, hd1_le]
    have hs2 : (u - min u 1) ^ 2 ≤ Umax ^ 2 := by nlinarith only [hd2_nn, hd2_le]
    have hnum : 2 * P.lip * (min u a_k - 0) ^ 2 + 2 * P.lip * (u - min u 1) ^ 2 ≤ 4 * P.lip * Umax ^ 2 := by
      nlinarith only [hs1, hs2, P.lip_nonneg]
    calc _ = (2 * P.lip * (min u a_k - 0) ^ 2 + 2 * P.lip * (u - min u 1) ^ 2) / (N : ℝ) := by ring
      _ ≤ 4 * P.lip * Umax ^ 2 / (N : ℝ) := div_le_div_of_nonneg_right hnum hN_pos.le
  have hE2 :
      ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (min u a_k - 0))) / Real.log B +
      ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (u - min u 1))) / Real.log B ≤
      2 * ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * Umax)) / Real.log B := by
    have hfac : 0 ≤ (N : ℝ) * (2 * C₁ + 2 * Real.log 2) := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
    have h1 : P.bound + P.lip * (min u a_k - 0) ≤ P.bound + P.lip * Umax := by nlinarith only [hd1_le, P.lip_nonneg]
    have h2 : P.bound + P.lip * (u - min u 1) ≤ P.bound + P.lip * Umax := by nlinarith only [hd2_le, P.lip_nonneg]
    have hnum : (N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (min u a_k - 0)) +
        (N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (u - min u 1)) ≤
        2 * ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * Umax)) := by
      nlinarith only [h1, h2, hfac]
    calc _ = ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (min u a_k - 0)) +
            (N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * (u - min u 1))) / Real.log B := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hnum hlogB_pos.le
  have htri := abs_sub_le
    ((1 / Real.log B) * ∑ q ∈ I1, (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) +
     (1 / Real.log B) * ∑ q ∈ I2, (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B))
    (P.anti (u - 0) - P.anti (u - min u a_k) + (P.anti (u - min u 1) - P.anti (u - u)))
    (bandOp A P.anti u)
  have htri_add :
      |((1 / Real.log B) * ∑ q ∈ I1, (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) +
        (1 / Real.log B) * ∑ q ∈ I2, (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B)) -
       (P.anti (u - 0) - P.anti (u - min u a_k) + (P.anti (u - min u 1) - P.anti (u - u)))| ≤
      |(1 / Real.log B) * ∑ q ∈ I1, (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) -
        (P.anti (u - 0) - P.anti (u - min u a_k))| +
      |(1 / Real.log B) * ∑ q ∈ I2, (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) -
        (P.anti (u - min u 1) - P.anti (u - u))| := by
    have heq : ((1 / Real.log B) * ∑ q ∈ I1, (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) +
        (1 / Real.log B) * ∑ q ∈ I2, (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B)) -
       (P.anti (u - 0) - P.anti (u - min u a_k) + (P.anti (u - min u 1) - P.anti (u - u))) =
      ((1 / Real.log B) * ∑ q ∈ I1, (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) -
        (P.anti (u - 0) - P.anti (u - min u a_k))) +
      ((1 / Real.log B) * ∑ q ∈ I2, (Real.log (q : ℝ) / (q : ℝ)) * P.val (u - Real.log (q : ℝ) / Real.log B) -
        (P.anti (u - min u 1) - P.anti (u - u))) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith only [htri, htri_add, hI1, hI2, hop_diff, hE1, hE2]

private lemma shell_contraction_lo {A Umax B δ₀ Δ hi_s hi_s1 M_b eps_s τ R_err : ℝ}
    {A_n B_n : ℕ} (P : VolterraProfile A Umax)
    (hA0 : 0 < A) (_hΔ : 0 < Δ) (hB2 : 2 ≤ B) (_hδ₀ : 0 < δ₀) (_hδA : δ₀ ≤ A / 4)
    (hhi_A : A ≤ hi_s) (hhi_U : hi_s1 ≤ Umax) (hhi_step : hi_s1 ≤ hi_s + Δ)
    (hMb : P.bound ≤ M_b) (hMb_pos : 0 < M_b) (heps_nn : 0 ≤ eps_s) (hτ_pos : 0 < τ)
    (hwt_Δ : (1 / Real.log B) * ∑ q ∈ (⌊B ^ Δ⌋₊).primesLE, Real.log (q : ℝ) / (q : ℝ) ≤ A / 2)
    (hwt_full : ∀ w, A ≤ w → w ≤ Umax →
      (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE, Real.log (q : ℝ) / (q : ℝ) ≤ Umax + 1)
    (hwt_tail : ∀ w, A ≤ w → w ≤ Umax →
      (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ⌊B ^ (w - δ₀)⌋₊ < q),
        Real.log (q : ℝ) / (q : ℝ) ≤ R_err)
    (hvol_err : ∀ w, A ≤ w → w ≤ Umax →
      w * (P.val w - bandDensity B A_n B_n w) -
      (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)),
        (Real.log (q : ℝ) / (q : ℝ)) *
          (P.val (w - Real.log (q : ℝ) / Real.log B) -
            bandDensity B A_n B_n (w - Real.log (q : ℝ) / Real.log B)) +
      M_b * R_err ≤ A * τ)
    (hih : ∀ v, δ₀ ≤ v → v ≤ hi_s → P.val v - eps_s ≤ bandDensity B A_n B_n v) :
    ∀ u, hi_s ≤ u → u ≤ hi_s1 →
      P.val u - (2 * ((Umax + 1) / A) * eps_s + 2 * τ) ≤ bandDensity B A_n B_n u := by
  have hB_pos : 0 < B := by linarith only [hB2]
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith only [hB2])
  let Eset : Set ℝ := { y | ∃ w : ℝ, hi_s ≤ w ∧ w ≤ hi_s1 ∧
      y = max 0 (P.val w - bandDensity B A_n B_n w) }
  intro u hu1 hu2
  have hne : Eset.Nonempty := ⟨_, ⟨u, hu1, hu2, rfl⟩⟩
  have hbdd : BddAbove Eset := ⟨M_b, by
    rintro y ⟨w, hw1, hw2, rfl⟩
    have hvb := (abs_le.mp (P.val_bound w (by linarith only [hA0, hhi_A, hw1]) (hw2.trans hhi_U))).2
    have hFnn := (bandDensity_bounds hB_pos A_n B_n w).1
    exact max_le hMb_pos.le (by linarith only [hvb, hFnn, hMb])⟩
  let M : ℝ := sSup Eset
  have hM_nn : 0 ≤ M := le_trans (le_max_left 0 _) (le_csSup hbdd ⟨u, hu1, hu2, rfl⟩)
  have hM_le : M ≤ (1 / 2) * M + ((Umax + 1) / A) * eps_s + τ := by
    refine csSup_le hne ?_
    rintro y ⟨w, hw1, hw2, rfl⟩
    refine max_le (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hM_nn)
      (mul_nonneg (div_nonneg (by linarith only [hA0, hhi_A, hw1, hw2, hhi_U]) hA0.le) heps_nn)) hτ_pos.le) ?_
    have hwA : A ≤ w := hhi_A.trans hw1
    have hwU : w ≤ Umax := hw2.trans hhi_U
    let Pok := (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n))
    have hpoint : ∀ q ∈ Pok,
        (Real.log (q : ℝ) / (q : ℝ)) *
          (P.val (w - Real.log (q : ℝ) / Real.log B) -
            bandDensity B A_n B_n (w - Real.log (q : ℝ) / Real.log B)) ≤
        (if q ≤ ⌊B ^ Δ⌋₊ then (Real.log (q : ℝ) / (q : ℝ)) * M else 0) +
        (Real.log (q : ℝ) / (q : ℝ)) * eps_s +
        (if ⌊B ^ (w - δ₀)⌋₊ < q then (Real.log (q : ℝ) / (q : ℝ)) * M_b else 0) := by
      intro q hq
      have hqm := Finset.mem_filter.mp hq
      have hqp : q.Prime := (Nat.mem_primesLE.mp hqm.1).2
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have hq_le_Bw : (q : ℝ) ≤ B ^ w :=
        (by exact_mod_cast (Nat.mem_primesLE.mp hqm.1).1 : (q : ℝ) ≤ (⌊B ^ w⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.rpow_nonneg hB_pos.le w))
      let tq : ℝ := Real.log (q : ℝ) / Real.log B
      have htq_nn : 0 ≤ tq := div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)) hlogB_pos.le
      have htq_le : tq ≤ w := by
        rw [div_le_iff₀ hlogB_pos, ← Real.log_rpow hB_pos]
        exact Real.log_le_log hq_pos hq_le_Bw
      have hwt_nn : 0 ≤ Real.log (q : ℝ) / (q : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)) hq_pos.le
      have hv0 : 0 ≤ w - tq := by linarith only [htq_le]
      have hvU : w - tq ≤ Umax := by linarith only [htq_nn, hwU]
      by_cases htail : ⌊B ^ (w - δ₀)⌋₊ < q
      · have hvb := (abs_le.mp (P.val_bound (w - tq) hv0 hvU)).2
        have hFnn := (bandDensity_bounds hB_pos A_n B_n (w - tq)).1
        have h1 := mul_le_mul_of_nonneg_left (by linarith only [hvb, hFnn, hMb] :
          P.val (w - tq) - bandDensity B A_n B_n (w - tq) ≤ M_b) hwt_nn
        have h2 : 0 ≤ (if q ≤ ⌊B ^ Δ⌋₊ then (Real.log (q : ℝ) / (q : ℝ)) * M else 0) := by
          split_ifs <;> positivity
        have h3 : 0 ≤ (Real.log (q : ℝ) / (q : ℝ)) * eps_s := by positivity
        simp only [htail, ↓reduceIte]; linarith only [h1, h2, h3]
      · push Not at htail
        have hq_le_tail : (q : ℝ) ≤ B ^ (w - δ₀) :=
          (by exact_mod_cast htail : (q : ℝ) ≤ (⌊B ^ (w - δ₀)⌋₊ : ℝ)).trans
            (Nat.floor_le (Real.rpow_nonneg hB_pos.le _))
        have hv_ge_δ : δ₀ ≤ w - tq := by
          have : tq ≤ w - δ₀ := by
            rw [div_le_iff₀ hlogB_pos, ← Real.log_rpow hB_pos]
            exact Real.log_le_log hq_pos hq_le_tail
          linarith only [this]
        by_cases hmid : w - tq ≤ hi_s
        · have hih_v := hih (w - tq) hv_ge_δ hmid
          have h1 := mul_le_mul_of_nonneg_left (by linarith only [hih_v] :
            P.val (w - tq) - bandDensity B A_n B_n (w - tq) ≤ eps_s) hwt_nn
          have h2 : 0 ≤ (if q ≤ ⌊B ^ Δ⌋₊ then (Real.log (q : ℝ) / (q : ℝ)) * M else 0) := by
            split_ifs <;> positivity
          have h3 : 0 ≤ (if ⌊B ^ (w - δ₀)⌋₊ < q then (Real.log (q : ℝ) / (q : ℝ)) * M_b else 0) := by
            split_ifs <;> positivity
          linarith only [h1, h2, h3]
        · push Not at hmid
          have hq_small : q ≤ ⌊B ^ Δ⌋₊ := by
            have htq_lt : tq < Δ := by linarith only [hmid, hw2, hhi_step]
            have hq_le_BΔ : (q : ℝ) ≤ B ^ Δ := by
              have hlogq : Real.log (q : ℝ) ≤ Δ * Real.log B := by
                have := (div_le_iff₀ hlogB_pos).mp htq_lt.le; linarith only [this]
              rw [← Real.log_rpow hB_pos] at hlogq
              exact (Real.log_le_log_iff hq_pos (Real.rpow_pos_of_pos hB_pos Δ)).mp hlogq
            exact Nat.le_floor hq_le_BΔ
          have hleM : P.val (w - tq) - bandDensity B A_n B_n (w - tq) ≤ M :=
            le_trans (le_max_right 0 _) (le_csSup hbdd ⟨w - tq, hmid.le, by linarith only [htq_nn, hw2], rfl⟩)
          have h1 := mul_le_mul_of_nonneg_left hleM hwt_nn
          simp only [hq_small, ↓reduceIte]
          have h2 : 0 ≤ (Real.log (q : ℝ) / (q : ℝ)) * eps_s := by positivity
          have h3 : 0 ≤ (if ⌊B ^ (w - δ₀)⌋₊ < q then (Real.log (q : ℝ) / (q : ℝ)) * M_b else 0) := by
            split_ifs <;> positivity
          linarith only [h1, h2, h3]
    have hsum_bd := Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_bd
    have hS1 : (1 / Real.log B) * ∑ q ∈ Pok,
        (if q ≤ ⌊B ^ Δ⌋₊ then (Real.log (q : ℝ) / (q : ℝ)) * M else 0) ≤ (A / 2) * M := by
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← mul_assoc]
      have hsub1 : Pok.filter (fun q => q ≤ ⌊B ^ Δ⌋₊) ⊆ (⌊B ^ Δ⌋₊).primesLE := fun q hq => by
        have hm := Finset.mem_filter.mp hq
        exact Nat.mem_primesLE.mpr ⟨hm.2, (Nat.mem_primesLE.mp (Finset.mem_filter.mp hm.1).1).2⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ)) hsub1 fun q hq _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt.le : (1 : ℝ) ≤ (q : ℝ))) (Nat.cast_nonneg q)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hwt_Δ) hM_nn
    have hS2 : (1 / Real.log B) * ∑ q ∈ Pok, (Real.log (q : ℝ) / (q : ℝ)) * eps_s ≤ (Umax + 1) * eps_s := by
      rw [← Finset.sum_mul, ← mul_assoc]
      have hsub2 : Pok ⊆ (⌊B ^ w⌋₊).primesLE := Finset.filter_subset _ _
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ)) hsub2 fun q hq _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt.le : (1 : ℝ) ≤ (q : ℝ))) (Nat.cast_nonneg q)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hwt_full w hwA hwU)) heps_nn
    have hS3 : (1 / Real.log B) * ∑ q ∈ Pok,
        (if ⌊B ^ (w - δ₀)⌋₊ < q then (Real.log (q : ℝ) / (q : ℝ)) * M_b else 0) ≤ M_b * R_err := by
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← mul_assoc]
      have hsub3 : Pok.filter (fun q => ⌊B ^ (w - δ₀)⌋₊ < q) ⊆
          (⌊B ^ w⌋₊).primesLE.filter (fun q => ⌊B ^ (w - δ₀)⌋₊ < q) := fun q hq => by
        have hm := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm.1).1, hm.2⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ)) hsub3 fun q hq _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2.one_lt.le : (1 : ℝ) ≤ (q : ℝ))) (Nat.cast_nonneg q)
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hwt_tail w hwA hwU)) hMb_pos.le).trans_eq (mul_comm _ _)
    have hmul_bd := mul_le_mul_of_nonneg_left hsum_bd (by positivity : (0 : ℝ) ≤ 1 / Real.log B)
    rw [mul_add, mul_add] at hmul_bd
    have hlin : w * (P.val w - bandDensity B A_n B_n w) ≤ (A / 2) * M + (Umax + 1) * eps_s + A * τ :=
      by linarith only [hvol_err w hwA hwU, hmul_bd, hS1, hS2, hS3]
    have hnum_nn : 0 ≤ (A / 2) * M + (Umax + 1) * eps_s + A * τ := by
      have : 0 ≤ Umax + 1 := by linarith only [hA0, hwA, hwU]
      positivity
    have hdiv_w : P.val w - bandDensity B A_n B_n w ≤ ((A / 2) * M + (Umax + 1) * eps_s + A * τ) / A :=
      ((le_div_iff₀ (lt_of_lt_of_le hA0 hwA)).mpr (by linarith only [hlin])).trans
        (div_le_div_of_nonneg_left hnum_nn hA0 hwA)
    have halg : ((A / 2) * M + (Umax + 1) * eps_s + A * τ) / A = (1 / 2) * M + ((Umax + 1) / A) * eps_s + τ := by
      field_simp [hA0.ne']
    linarith only [hdiv_w, halg]
  have huM : P.val u - bandDensity B A_n B_n u ≤ M :=
    le_trans (le_max_right 0 _) (le_csSup hbdd ⟨u, hu1, hu2, rfl⟩)
  linarith only [hM_le, huM]

private lemma shell_contraction_hi {A Umax B δ₀ Δ hi_s hi_s1 M_b eps_s τ R_err : ℝ}
    {A_n B_n : ℕ} (P : VolterraProfile A Umax)
    (hA0 : 0 < A) (_hΔ : 0 < Δ) (hB2 : 2 ≤ B) (_hδ₀ : 0 < δ₀) (_hδA : δ₀ ≤ A / 4)
    (hhi_A : A ≤ hi_s) (hhi_U : hi_s1 ≤ Umax) (hhi_step : hi_s1 ≤ hi_s + Δ)
    (hMb : P.bound + 1 ≤ M_b) (hMb_pos : 0 < M_b) (heps_nn : 0 ≤ eps_s) (hτ_pos : 0 < τ)
    (hwt_Δ : (1 / Real.log B) * ∑ q ∈ (⌊B ^ Δ⌋₊).primesLE, Real.log (q : ℝ) / (q : ℝ) ≤ A / 2)
    (hwt_full : ∀ w, A ≤ w → w ≤ Umax →
      (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE, Real.log (q : ℝ) / (q : ℝ) ≤ Umax + 1)
    (hwt_tail : ∀ w, A ≤ w → w ≤ Umax →
      (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ⌊B ^ (w - δ₀)⌋₊ < q),
        Real.log (q : ℝ) / (q : ℝ) ≤ R_err)
    (hvol_err : ∀ w, A ≤ w → w ≤ Umax →
      w * (bandDensity B A_n B_n w - P.val w) -
      (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n)),
        (Real.log (q : ℝ) / (q : ℝ)) *
          (bandDensity B A_n B_n (w - Real.log (q : ℝ) / Real.log B) -
            P.val (w - Real.log (q : ℝ) / Real.log B)) +
      M_b * R_err ≤ A * τ)
    (hih : ∀ v, δ₀ ≤ v → v ≤ hi_s → bandDensity B A_n B_n v ≤ P.val v + eps_s) :
    ∀ u, hi_s ≤ u → u ≤ hi_s1 →
      bandDensity B A_n B_n u ≤ P.val u + (2 * ((Umax + 1) / A) * eps_s + 2 * τ) := by
  have hB_pos : 0 < B := by linarith only [hB2]
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith only [hB2])
  let Eset : Set ℝ := { y | ∃ w : ℝ, hi_s ≤ w ∧ w ≤ hi_s1 ∧
      y = max 0 (bandDensity B A_n B_n w - P.val w) }
  intro u hu1 hu2
  have hne : Eset.Nonempty := ⟨_, ⟨u, hu1, hu2, rfl⟩⟩
  have hbdd : BddAbove Eset := ⟨M_b, by
    rintro y ⟨w, hw1, hw2, rfl⟩
    have hvb := (abs_le.mp (P.val_bound w (by linarith only [hA0, hhi_A, hw1]) (hw2.trans hhi_U))).1
    have hFle := (bandDensity_bounds hB_pos A_n B_n w).2
    exact max_le hMb_pos.le (by linarith only [hvb, hFle, hMb])⟩
  let M : ℝ := sSup Eset
  have hM_nn : 0 ≤ M := le_trans (le_max_left 0 _) (le_csSup hbdd ⟨u, hu1, hu2, rfl⟩)
  have hM_le : M ≤ (1 / 2) * M + ((Umax + 1) / A) * eps_s + τ := by
    refine csSup_le hne ?_
    rintro y ⟨w, hw1, hw2, rfl⟩
    refine max_le (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hM_nn)
      (mul_nonneg (div_nonneg (by linarith only [hA0, hhi_A, hw1, hw2, hhi_U]) hA0.le) heps_nn)) hτ_pos.le) ?_
    have hwA : A ≤ w := hhi_A.trans hw1
    have hwU : w ≤ Umax := hw2.trans hhi_U
    let Pok := (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_n < q ∧ q ≤ B_n))
    have hpoint : ∀ q ∈ Pok,
        (Real.log (q : ℝ) / (q : ℝ)) *
          (bandDensity B A_n B_n (w - Real.log (q : ℝ) / Real.log B) -
            P.val (w - Real.log (q : ℝ) / Real.log B)) ≤
        (if q ≤ ⌊B ^ Δ⌋₊ then (Real.log (q : ℝ) / (q : ℝ)) * M else 0) +
        (Real.log (q : ℝ) / (q : ℝ)) * eps_s +
        (if ⌊B ^ (w - δ₀)⌋₊ < q then (Real.log (q : ℝ) / (q : ℝ)) * M_b else 0) := by
      intro q hq
      have hqm := Finset.mem_filter.mp hq
      have hqp : q.Prime := (Nat.mem_primesLE.mp hqm.1).2
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have hq_le_Bw : (q : ℝ) ≤ B ^ w :=
        (by exact_mod_cast (Nat.mem_primesLE.mp hqm.1).1 : (q : ℝ) ≤ (⌊B ^ w⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.rpow_nonneg hB_pos.le w))
      let tq : ℝ := Real.log (q : ℝ) / Real.log B
      have htq_nn : 0 ≤ tq := div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)) hlogB_pos.le
      have htq_le : tq ≤ w := by
        rw [div_le_iff₀ hlogB_pos, ← Real.log_rpow hB_pos]
        exact Real.log_le_log hq_pos hq_le_Bw
      have hwt_nn : 0 ≤ Real.log (q : ℝ) / (q : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)) hq_pos.le
      have hv0 : 0 ≤ w - tq := by linarith only [htq_le]
      have hvU : w - tq ≤ Umax := by linarith only [htq_nn, hwU]
      by_cases htail : ⌊B ^ (w - δ₀)⌋₊ < q
      · have hvb := (abs_le.mp (P.val_bound (w - tq) hv0 hvU)).1
        have hFle := (bandDensity_bounds hB_pos A_n B_n (w - tq)).2
        have h1 := mul_le_mul_of_nonneg_left (by linarith only [hvb, hFle, hMb] :
          bandDensity B A_n B_n (w - tq) - P.val (w - tq) ≤ M_b) hwt_nn
        have h2 : 0 ≤ (if q ≤ ⌊B ^ Δ⌋₊ then (Real.log (q : ℝ) / (q : ℝ)) * M else 0) := by
          split_ifs <;> positivity
        have h3 : 0 ≤ (Real.log (q : ℝ) / (q : ℝ)) * eps_s := by positivity
        simp only [htail, ↓reduceIte]; linarith only [h1, h2, h3]
      · push Not at htail
        have hq_le_tail : (q : ℝ) ≤ B ^ (w - δ₀) :=
          (by exact_mod_cast htail : (q : ℝ) ≤ (⌊B ^ (w - δ₀)⌋₊ : ℝ)).trans
            (Nat.floor_le (Real.rpow_nonneg hB_pos.le _))
        have hv_ge_δ : δ₀ ≤ w - tq := by
          have : tq ≤ w - δ₀ := by
            rw [div_le_iff₀ hlogB_pos, ← Real.log_rpow hB_pos]
            exact Real.log_le_log hq_pos hq_le_tail
          linarith only [this]
        by_cases hmid : w - tq ≤ hi_s
        · have hih_v := hih (w - tq) hv_ge_δ hmid
          have h1 := mul_le_mul_of_nonneg_left (by linarith only [hih_v] :
            bandDensity B A_n B_n (w - tq) - P.val (w - tq) ≤ eps_s) hwt_nn
          have h2 : 0 ≤ (if q ≤ ⌊B ^ Δ⌋₊ then (Real.log (q : ℝ) / (q : ℝ)) * M else 0) := by
            split_ifs <;> positivity
          have h3 : 0 ≤ (if ⌊B ^ (w - δ₀)⌋₊ < q then (Real.log (q : ℝ) / (q : ℝ)) * M_b else 0) := by
            split_ifs <;> positivity
          linarith only [h1, h2, h3]
        · push Not at hmid
          have hq_small : q ≤ ⌊B ^ Δ⌋₊ := by
            have htq_lt : tq < Δ := by linarith only [hmid, hw2, hhi_step]
            have hq_le_BΔ : (q : ℝ) ≤ B ^ Δ := by
              have hlogq : Real.log (q : ℝ) ≤ Δ * Real.log B := by
                have := (div_le_iff₀ hlogB_pos).mp htq_lt.le; linarith only [this]
              rw [← Real.log_rpow hB_pos] at hlogq
              exact (Real.log_le_log_iff hq_pos (Real.rpow_pos_of_pos hB_pos Δ)).mp hlogq
            exact Nat.le_floor hq_le_BΔ
          have hleM : bandDensity B A_n B_n (w - tq) - P.val (w - tq) ≤ M :=
            le_trans (le_max_right 0 _) (le_csSup hbdd ⟨w - tq, hmid.le, by linarith only [htq_nn, hw2], rfl⟩)
          have h1 := mul_le_mul_of_nonneg_left hleM hwt_nn
          simp only [hq_small, ↓reduceIte]
          have h2 : 0 ≤ (Real.log (q : ℝ) / (q : ℝ)) * eps_s := by positivity
          have h3 : 0 ≤ (if ⌊B ^ (w - δ₀)⌋₊ < q then (Real.log (q : ℝ) / (q : ℝ)) * M_b else 0) := by
            split_ifs <;> positivity
          linarith only [h1, h2, h3]
    have hsum_bd := Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_bd
    have hS1 : (1 / Real.log B) * ∑ q ∈ Pok,
        (if q ≤ ⌊B ^ Δ⌋₊ then (Real.log (q : ℝ) / (q : ℝ)) * M else 0) ≤ (A / 2) * M := by
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← mul_assoc]
      have hsub1 : Pok.filter (fun q => q ≤ ⌊B ^ Δ⌋₊) ⊆ (⌊B ^ Δ⌋₊).primesLE := fun q hq => by
        have hm := Finset.mem_filter.mp hq
        exact Nat.mem_primesLE.mpr ⟨hm.2, (Nat.mem_primesLE.mp (Finset.mem_filter.mp hm.1).1).2⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ)) hsub1 fun q hq _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt.le : (1 : ℝ) ≤ (q : ℝ))) (Nat.cast_nonneg q)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hwt_Δ) hM_nn
    have hS2 : (1 / Real.log B) * ∑ q ∈ Pok, (Real.log (q : ℝ) / (q : ℝ)) * eps_s ≤ (Umax + 1) * eps_s := by
      rw [← Finset.sum_mul, ← mul_assoc]
      have hsub2 : Pok ⊆ (⌊B ^ w⌋₊).primesLE := Finset.filter_subset _ _
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ)) hsub2 fun q hq _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt.le : (1 : ℝ) ≤ (q : ℝ))) (Nat.cast_nonneg q)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hwt_full w hwA hwU)) heps_nn
    have hS3 : (1 / Real.log B) * ∑ q ∈ Pok,
        (if ⌊B ^ (w - δ₀)⌋₊ < q then (Real.log (q : ℝ) / (q : ℝ)) * M_b else 0) ≤ M_b * R_err := by
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← mul_assoc]
      have hsub3 : Pok.filter (fun q => ⌊B ^ (w - δ₀)⌋₊ < q) ⊆
          (⌊B ^ w⌋₊).primesLE.filter (fun q => ⌊B ^ (w - δ₀)⌋₊ < q) := fun q hq => by
        have hm := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm.1).1, hm.2⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ)) hsub3 fun q hq _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2.one_lt.le : (1 : ℝ) ≤ (q : ℝ))) (Nat.cast_nonneg q)
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hwt_tail w hwA hwU)) hMb_pos.le).trans_eq (mul_comm _ _)
    have hmul_bd := mul_le_mul_of_nonneg_left hsum_bd (by positivity : (0 : ℝ) ≤ 1 / Real.log B)
    rw [mul_add, mul_add] at hmul_bd
    have hlin : w * (bandDensity B A_n B_n w - P.val w) ≤ (A / 2) * M + (Umax + 1) * eps_s + A * τ :=
      by linarith only [hvol_err w hwA hwU, hmul_bd, hS1, hS2, hS3]
    have hnum_nn : 0 ≤ (A / 2) * M + (Umax + 1) * eps_s + A * τ := by
      have : 0 ≤ Umax + 1 := by linarith only [hA0, hwA, hwU]
      positivity
    have hdiv_w : bandDensity B A_n B_n w - P.val w ≤ ((A / 2) * M + (Umax + 1) * eps_s + A * τ) / A :=
      ((le_div_iff₀ (lt_of_lt_of_le hA0 hwA)).mpr (by linarith only [hlin])).trans
        (div_le_div_of_nonneg_left hnum_nn hA0 hwA)
    have halg : ((A / 2) * M + (Umax + 1) * eps_s + A * τ) / A = (1 / 2) * M + ((Umax + 1) / A) * eps_s + τ := by
      field_simp [hA0.ne']
    linarith only [hdiv_w, halg]
  have huM : bandDensity B A_n B_n u - P.val u ≤ M :=
    le_trans (le_max_right 0 _) (le_csSup hbdd ⟨u, hu1, hu2, rfl⟩)
  linarith only [hM_le, huM]

theorem bandDensity_comparison {A Umax : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hU : 1 ≤ Umax)
    (P_lo P_hi : VolterraProfile A Umax)
    (hinit_lo : ∀ u, 0 ≤ u → u ≤ A → P_lo.val u ≤ 1)
    (hinit_hi : ∀ u, 0 ≤ u → u ≤ A → 1 ≤ P_hi.val u)
    (hsub : ∀ u, A ≤ u → u ≤ Umax → u * P_lo.val u ≤ bandOp A P_lo.anti u)
    (hsup : ∀ u, A ≤ u → u ≤ Umax → bandOp A P_hi.anti u ≤ u * P_hi.val u)
    {A_k B_k : ℕ → ℕ}
    (hB_top : Tendsto (fun k => (B_k k : ℝ)) atTop atTop)
    (hA_ratio : Tendsto (fun k => Real.log (A_k k : ℝ) / Real.log (B_k k : ℝ)) atTop (𝓝 A)) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop, ∀ u : ℝ, A / 2 ≤ u → u ≤ Umax →
        P_lo.val u - η ≤ bandDensity (B_k k : ℝ) (A_k k) (B_k k) u ∧
        bandDensity (B_k k : ℝ) (A_k k) (B_k k) u ≤ P_hi.val u + η := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := GranvilleLumley.MertensBand.mertens_first_bound
  obtain ⟨C_D, hCD_nn, hCD⟩ := bandDensity_volterra_err
  obtain ⟨K_R, hKR_nn, hKR⟩ := GranvilleLumley.MertensBand.bandRecipSum_bound
  intro η hη
  let Δ : ℝ := A / 4
  have hΔ_pos : 0 < Δ := by positivity
  let K_steps : ℕ := ⌈Umax / Δ⌉₊
  let α : ℝ := max 1 (2 * (Umax + 1) / A)
  have hα_ge1 : 1 ≤ α := le_max_left _ _
  let M_b : ℝ := max P_lo.bound P_hi.bound + 1
  let M_l : ℝ := max P_lo.lip P_hi.lip + 1
  have hMb_pos : 0 < M_b := by linarith only [P_lo.bound_nonneg, le_max_left P_lo.bound P_hi.bound]
  have hMl_pos : 0 < M_l := by linarith only [P_lo.lip_nonneg, le_max_left P_lo.lip P_hi.lip]
  let scaleK : ℝ := (2 * α + 1) ^ (K_steps + 1)
  have hscaleK_pos : 0 < scaleK := by positivity
  let τ : ℝ := η / (8 * scaleK)
  have hτ_pos : 0 < τ := by positivity
  let δ₀ : ℝ := min (A / 4) (τ * A / (16 * M_b))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ₀_le : δ₀ ≤ A / 4 := min_le_left _ _
  let N : ℕ := max 1 ⌈(32 * M_l * Umax ^ 2) / (A * τ)⌉₊
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_err : 4 * M_l * Umax ^ 2 / (N : ℝ) ≤ A * τ / 8 := by
    have h1 : (32 * M_l * Umax ^ 2) / (A * τ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 := (div_le_iff₀ (mul_pos hA0 hτ_pos)).mp h1
    rw [div_le_iff₀ hN_pos]; nlinarith only [h2]
  have hlogB_top : Tendsto (fun k => Real.log (B_k k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hB_top
  have hBδ_top : Tendsto (fun k => (B_k k : ℝ) ^ δ₀) atTop atTop :=
    (tendsto_rpow_atTop hδ₀_pos).comp hB_top
  let gapA : ℝ := min (A / 4) (min (1 - A) (A * τ / (32 * (M_b + M_l * Umax + 1))))
  have hgapA_pos : 0 < gapA := lt_min (by positivity) (lt_min (by linarith only [hA1]) (by positivity))
  let C_tot : ℝ := C_D + 2 * (N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (M_b + M_l * Umax) +
      (2 * C₁ + 2 * Real.log 2) * (M_b + 2) + K_R + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCtot_pos : 0 < C_tot := by positivity
  let LB_req : ℝ := max (16 * C_tot / (A * τ))
      (max (4 * (2 * C₁ + 2 * Real.log 2) / A) (max (4 * (2 * C₁ + 2 * Real.log 2))
        (8 * K_R / (A * τ) + 4 / A)))
  filter_upwards [hB_top.eventually_ge_atTop 4,
    hlogB_top.eventually_ge_atTop (max 2 LB_req),
    hBδ_top.eventually_ge_atTop (max 2 (2 / τ)),
    hA_ratio.eventually (Metric.ball_mem_nhds A hgapA_pos)] with k hB4 hlogB hBδ hAr
  let B : ℝ := (B_k k : ℝ)
  have hB2 : 2 ≤ B := by linarith only [hB4]
  have hB_pos : 0 < B := by linarith only [hB4]
  have hlogB_pos : 0 < Real.log B := lt_of_lt_of_le (by norm_num) ((le_max_left 2 _).trans hlogB)
  have hlogB_ge : LB_req ≤ Real.log B := (le_max_right 2 _).trans hlogB
  let a_k : ℝ := Real.log (A_k k : ℝ) / Real.log B
  have ha_dist : |a_k - A| < gapA := by simpa [Real.dist_eq, a_k, B] using hAr
  have ha_pos : A / 2 < a_k := by
    have : gapA ≤ A / 4 := min_le_left _ _
    linarith only [(abs_lt.mp ha_dist).1, this, hA0]
  have hAk_pos : 0 < A_k k := by
    by_contra h0; push Not at h0
    have hz : A_k k = 0 := Nat.eq_zero_of_le_zero h0
    have : a_k = 0 := by simp [a_k, hz]
    linarith only [ha_pos, this, hA0]
  have hlogA_ge : (A / 2) * Real.log B ≤ Real.log (A_k k : ℝ) := by
    have := (lt_div_iff₀ hlogB_pos).mp ha_pos; linarith only [this]
  have hAk_ge2 : 2 ≤ A_k k := by
    have hLB4 : 4 / A ≤ Real.log B :=
      (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hKR_nn) (mul_pos hA0 hτ_pos).le] :
        4 / A ≤ 8 * K_R / (A * τ) + 4 / A).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogB_ge)))
    have h1 : 2 ≤ (A / 2) * Real.log B := by
      have := mul_le_mul_of_nonneg_left hLB4 (by positivity : (0 : ℝ) ≤ A / 2)
      have halg : A / 2 * (4 / A) = 2 := by field_simp [hA0.ne']; ring
      linarith only [this, halg]
    have h2 : Real.log 2 < 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hgt2 : (2 : ℝ) < (A_k k : ℝ) := by
      by_contra hle; push Not at hle
      have := Real.log_le_log (by exact_mod_cast hAk_pos) hle
      linarith only [this, hlogA_ge, h1, h2]
    exact_mod_cast hgt2.le
  have hBa_eq : B ^ a_k = (A_k k : ℝ) := by
    rw [Real.rpow_def_of_pos hB_pos, mul_div_cancel₀ _ hlogB_pos.ne',
      Real.exp_log (by exact_mod_cast hAk_pos)]
  have hAB_le : A_k k ≤ B_k k := by
    have hgap1 : gapA ≤ 1 - A := (min_le_right _ _).trans (min_le_left _ _)
    have ha_lt1 : a_k ≤ 1 := by linarith only [(abs_lt.mp ha_dist).2, hgap1]
    have hle : (A_k k : ℝ) ≤ (B_k k : ℝ) := by
      rw [← hBa_eq]
      simpa [B, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hB2] : (1 : ℝ) ≤ B) ha_lt1
    exact_mod_cast hle
  have hC_div : C_tot / Real.log B ≤ A * τ / 16 := by
    have hLB1 : 16 * C_tot / (A * τ) ≤ Real.log B := (le_max_left _ _).trans hlogB_ge
    rw [div_le_iff₀ hlogB_pos]
    have := mul_le_mul_of_nonneg_left hLB1 (by positivity : (0 : ℝ) ≤ A * τ / 16)
    have halg : A * τ / 16 * (16 * C_tot / (A * τ)) = C_tot := by field_simp [hA0.ne', hτ_pos.ne']
    linarith only [this, halg]
  have hwt_Δ : (1 / Real.log B) * ∑ q ∈ (⌊B ^ Δ⌋₊).primesLE, Real.log (q : ℝ) / (q : ℝ) ≤ A / 2 := by
    have hm := mertens_interval_diff hC₁_nn hC₁ hB2 le_rfl hΔ_pos.le
    have hfil : (⌊B ^ Δ⌋₊).primesLE.filter (fun q => ⌊B ^ (0 : ℝ)⌋₊ < q) = (⌊B ^ Δ⌋₊).primesLE := by
      ext q; simp only [Real.rpow_zero, Nat.floor_one, Finset.mem_filter, Nat.mem_primesLE,
        and_iff_left_iff_imp]
      intro h; have := h.2.two_le; omega
    rw [hfil, sub_zero] at hm
    have hLB2 : 4 * (2 * C₁ + 2 * Real.log 2) / A ≤ Real.log B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogB_ge)
    have hrem : (2 * C₁ + 2 * Real.log 2) / Real.log B ≤ A / 4 := by
      rw [div_le_iff₀ hlogB_pos]
      have := mul_le_mul_of_nonneg_left hLB2 (by positivity : (0 : ℝ) ≤ A / 4)
      have halg : A / 4 * (4 * (2 * C₁ + 2 * Real.log 2) / A) = 2 * C₁ + 2 * Real.log 2 := by field_simp [hA0.ne']
      linarith only [this, halg]
    have hsum := mul_le_mul_of_nonneg_left (abs_le.mp hm).2 (by positivity : (0 : ℝ) ≤ 1 / Real.log B)
    have halg : (1 / Real.log B) * (Δ * Real.log B + (2 * C₁ + 2 * Real.log 2)) =
        Δ + (2 * C₁ + 2 * Real.log 2) / Real.log B := by field_simp [hlogB_pos.ne']
    linarith only [hsum, halg, hrem, show Δ = A / 4 from rfl]
  have hwt_full : ∀ w, A ≤ w → w ≤ Umax →
      (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE, Real.log (q : ℝ) / (q : ℝ) ≤ Umax + 1 := by
    intro w hwA hwU
    have hm := mertens_interval_diff hC₁_nn hC₁ hB2 le_rfl (hA0.le.trans hwA)
    have hfil : (⌊B ^ w⌋₊).primesLE.filter (fun q => ⌊B ^ (0 : ℝ)⌋₊ < q) = (⌊B ^ w⌋₊).primesLE := by
      ext q; simp only [Real.rpow_zero, Nat.floor_one, Finset.mem_filter, Nat.mem_primesLE,
        and_iff_left_iff_imp]
      intro h; have := h.2.two_le; omega
    rw [hfil, sub_zero] at hm
    have hLB3 : 4 * (2 * C₁ + 2 * Real.log 2) ≤ Real.log B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogB_ge))
    have hrem : (2 * C₁ + 2 * Real.log 2) / Real.log B ≤ 1 := by
      rw [div_le_one hlogB_pos]; linarith only [hLB3, hC₁_nn, hlog2_pos]
    have hsum := mul_le_mul_of_nonneg_left (abs_le.mp hm).2 (by positivity : (0 : ℝ) ≤ 1 / Real.log B)
    have halg : (1 / Real.log B) * (w * Real.log B + (2 * C₁ + 2 * Real.log 2)) =
        w + (2 * C₁ + 2 * Real.log 2) / Real.log B := by field_simp [hlogB_pos.ne']
    linarith only [hsum, halg, hrem, hwU]
  let R_err : ℝ := δ₀ + (2 * C₁ + 2 * Real.log 2) / Real.log B
  have hwt_tail : ∀ w, A ≤ w → w ≤ Umax →
      (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ⌊B ^ (w - δ₀)⌋₊ < q),
        Real.log (q : ℝ) / (q : ℝ) ≤ R_err := by
    intro w hwA _
    have hm := mertens_interval_diff hC₁_nn hC₁ (s₁ := w - δ₀) (s₂ := w) hB2
      (by linarith only [hwA, hδ₀_le, hA0]) (by linarith only [hδ₀_pos])
    rw [show w - (w - δ₀) = δ₀ by ring] at hm
    have hsum := mul_le_mul_of_nonneg_left (abs_le.mp hm).2 (by positivity : (0 : ℝ) ≤ 1 / Real.log B)
    have halg : (1 / Real.log B) * (δ₀ * Real.log B + (2 * C₁ + 2 * Real.log 2)) = R_err := by
      simp only [R_err]; field_simp [hlogB_pos.ne']
    linarith only [hsum, halg]
  have herr_profile : ∀ (P : VolterraProfile A Umax), P.bound ≤ M_b → P.lip ≤ M_l →
      ∀ w, A ≤ w → w ≤ Umax →
        |(1 / Real.log B) *
            ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
              (Real.log (q : ℝ) / (q : ℝ)) * P.val (w - Real.log (q : ℝ) / Real.log B) -
          bandOp A P.anti w| + C_D / Real.log B + M_b * R_err ≤ A * τ := by
    intro P hPb hPl w hwA hwU
    have hop := prime_bandOp_approx P hC₁_nn hC₁ hB2 hA0 (lt_trans (by positivity) ha_pos) hwA hwU hN1 hBa_eq hAB_le
    have h1 : 4 * P.lip * Umax ^ 2 / (N : ℝ) ≤ A * τ / 8 := by
      have : 4 * P.lip * Umax ^ 2 ≤ 4 * M_l * Umax ^ 2 := by nlinarith only [hPl, sq_nonneg Umax]
      exact (div_le_div_of_nonneg_right this hN_pos.le).trans hN_err
    have h2 : (P.bound + P.lip * Umax) * |a_k - A| ≤ A * τ / 8 := by
      have hgap_bd : gapA ≤ A * τ / (32 * (M_b + M_l * Umax + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have ha1 : P.bound + P.lip * Umax ≤ M_b + M_l * Umax + 1 := by
        nlinarith only [hPb, hPl, hU]
      have ha2 : (P.bound + P.lip * Umax) * |a_k - A| ≤
          (M_b + M_l * Umax + 1) * (A * τ / (32 * (M_b + M_l * Umax + 1))) :=
        mul_le_mul ha1 (ha_dist.le.trans hgap_bd) (abs_nonneg _) (by positivity)
      have ha3 : (M_b + M_l * Umax + 1) * (A * τ / (32 * (M_b + M_l * Umax + 1))) = A * τ / 32 := by
        field_simp [(by positivity : (0 : ℝ) < M_b + M_l * Umax + 1).ne']
      have hAt : 0 < A * τ := mul_pos hA0 hτ_pos
      linarith only [ha2, ha3, hAt]
    have h3 : M_b * δ₀ ≤ A * τ / 16 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (A / 4) _ : δ₀ ≤ τ * A / (16 * M_b)) hMb_pos.le
      have halg : M_b * (τ * A / (16 * M_b)) = A * τ / 16 := by field_simp [hMb_pos.ne']
      linarith only [this, halg]
    have h4 : (2 * ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * Umax)) +
        C_D + M_b * (2 * C₁ + 2 * Real.log 2)) / Real.log B ≤ A * τ / 16 := by
      have hnum : 2 * ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * Umax)) +
          C_D + M_b * (2 * C₁ + 2 * Real.log 2) ≤ C_tot := by
        have hfac : 0 ≤ 2 * (N : ℝ) * (2 * C₁ + 2 * Real.log 2) := by positivity
        have hle : P.bound + P.lip * Umax ≤ M_b + M_l * Umax := by nlinarith only [hPb, hPl, hU]
        have hrem : 0 ≤ 2 * (2 * C₁ + 2 * Real.log 2) + K_R + 1 := by positivity
        nlinarith only [hfac, hle, hrem, show C_tot = C_D + 2 * (N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (M_b + M_l * Umax) +
          (2 * C₁ + 2 * Real.log 2) * (M_b + 2) + K_R + 1 from rfl]
      exact (div_le_div_of_nonneg_right hnum hlogB_pos.le).trans hC_div
    have hR_exp : 2 * ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * Umax)) / Real.log B +
        C_D / Real.log B + M_b * R_err =
        (2 * ((N : ℝ) * (2 * C₁ + 2 * Real.log 2) * (P.bound + P.lip * Umax)) +
          C_D + M_b * (2 * C₁ + 2 * Real.log 2)) / Real.log B + M_b * δ₀ := by
      simp only [R_err]; ring
    have hAt : 0 < A * τ := mul_pos hA0 hτ_pos
    linarith only [hop, h1, h2, h3, h4, hR_exp, hAt]
  have hbase_lo : ∀ u, δ₀ ≤ u → u ≤ A → P_lo.val u - τ ≤ bandDensity B (A_k k) (B_k k) u := by
    intro u hu1 hu2
    have hBu : 2 / τ ≤ B ^ u :=
      (le_max_right 2 _).trans (hBδ.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hB2]) hu1))
    have hgap_bd : (A * Real.log B - Real.log (A_k k : ℝ)) / Real.log (A_k k : ℝ) ≤ τ / 4 := by
      have hlogA_pos : 0 < Real.log (A_k k : ℝ) := lt_of_lt_of_le (by positivity) hlogA_ge
      have hnum : A * Real.log B - Real.log (A_k k : ℝ) ≤ gapA * Real.log B := by
        have h1 : A - a_k ≤ gapA := by linarith only [(abs_lt.mp ha_dist).1]
        have h2 := mul_le_mul_of_nonneg_right h1 hlogB_pos.le
        have h3 : a_k * Real.log B = Real.log (A_k k : ℝ) := div_mul_cancel₀ _ hlogB_pos.ne'
        linarith only [h2, h3]
      have hgap2 : gapA ≤ A * τ / (32 * (M_b + M_l * Umax + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hgap3 : gapA ≤ A * τ / 8 := by
        have hden : (1 : ℝ) ≤ M_b + M_l * Umax + 1 := by
          have : 0 ≤ M_l * Umax := by nlinarith only [hMl_pos, hU]
          linarith only [hMb_pos, this]
        have : A * τ / (32 * (M_b + M_l * Umax + 1)) ≤ A * τ / 32 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hden])
        have hAt : 0 < A * τ := mul_pos hA0 hτ_pos
        linarith only [hgap2, this, hAt]
      rw [div_le_iff₀ hlogA_pos]
      have hm1 : (τ / 4) * ((A / 2) * Real.log B) ≤ (τ / 4) * Real.log (A_k k : ℝ) :=
        mul_le_mul_of_nonneg_left hlogA_ge (by positivity)
      have hm2 : gapA * Real.log B ≤ (A * τ / 8) * Real.log B :=
        mul_le_mul_of_nonneg_right hgap3 hlogB_pos.le
      linarith only [hnum, hm1, hm2]
    have hKR_bd : K_R / Real.log (A_k k : ℝ) ≤ τ / 4 := by
      have hLBk : 8 * K_R / (A * τ) ≤ Real.log B :=
        (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA0.le] :
          8 * K_R / (A * τ) ≤ 8 * K_R / (A * τ) + 4 / A).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogB_ge)))
      have hlogA_pos : 0 < Real.log (A_k k : ℝ) := lt_of_lt_of_le (by positivity) hlogA_ge
      rw [div_le_iff₀ hlogA_pos]
      have hm1 : (τ / 4) * ((A / 2) * Real.log B) ≤ (τ / 4) * Real.log (A_k k : ℝ) :=
        mul_le_mul_of_nonneg_left hlogA_ge (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hLBk (by positivity : (0 : ℝ) ≤ (τ / 4) * (A / 2))
      have halg : (τ / 4) * (A / 2) * (8 * K_R / (A * τ)) = K_R := by field_simp [hA0.ne', hτ_pos.ne']; ring
      linarith only [hm1, hm2, halg]
    have h1 := bandDensity_base_lower (B_n := B_k k) hA0 hτ_pos hB2 hAk_ge2 hKR_nn hKR hu2 hBu hlogA_ge hgap_bd hKR_bd
    have h2 := hinit_lo u (hδ₀_pos.le.trans hu1) hu2
    linarith only [h1, h2]
  have hshell : ∀ s : ℕ, ∀ u : ℝ, δ₀ ≤ u → u ≤ min Umax (A + (s : ℝ) * Δ) →
      P_lo.val u - (2 * α + 1) ^ s * τ ≤ bandDensity B (A_k k) (B_k k) u ∧
      bandDensity B (A_k k) (B_k k) u ≤ P_hi.val u + (2 * α + 1) ^ s * τ := by
    intro s
    induction s with
    | zero =>
      intro u hu1 hu2
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul, le_min_iff] at hu2 ⊢
      exact ⟨hbase_lo u hu1 hu2.2,
        by linarith only [(bandDensity_bounds hB_pos (A_k k) (B_k k) u).2, hinit_hi u (hδ₀_pos.le.trans hu1) hu2.2, hτ_pos]⟩
    | succ s ih =>
      let eps_s : ℝ := (2 * α + 1) ^ s * τ
      have heps_nn : 0 ≤ eps_s := by positivity
      let hi_s : ℝ := min Umax (A + (s : ℝ) * Δ)
      let hi_s1 : ℝ := min Umax (A + ((s + 1 : ℕ) : ℝ) * Δ)
      have hhi_A : A ≤ hi_s := le_min (hA1.le.trans hU) (by nlinarith only [Nat.cast_nonneg (α := ℝ) s, hΔ_pos])
      have hhi_step : hi_s1 ≤ hi_s + Δ := by
        dsimp only [hi_s, hi_s1]
        rcases min_cases Umax (A + (s : ℝ) * Δ) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; linarith only [min_le_left Umax (A + ((s + 1 : ℕ) : ℝ) * Δ), hΔ_pos]
        · rw [heq]
          have h1 := min_le_right Umax (A + ((s + 1 : ℕ) : ℝ) * Δ)
          push_cast at h1 ⊢
          linarith only [h1, show A + ((s : ℝ) + 1) * Δ = A + (s : ℝ) * Δ + Δ by ring]
      have hstep_grow : 2 * ((Umax + 1) / A) * eps_s + 2 * τ ≤ (2 * α + 1) ^ (s + 1) * τ := by
        have hα_bd : 2 * ((Umax + 1) / A) ≤ α := by
          have := le_max_right (1 : ℝ) (2 * (Umax + 1) / A)
          linarith only [this, show 2 * ((Umax + 1) / A) = 2 * (Umax + 1) / A by ring]
        have hpow1 : (1 : ℝ) ≤ (2 * α + 1) ^ s := one_le_pow₀ (by linarith only [hα_ge1])
        have hpow_step : (2 * α + 1) ^ (s + 1) * τ = (2 * α + 1) * eps_s := by simp only [eps_s, pow_succ]; ring
        have h1 := mul_le_mul_of_nonneg_right hα_bd heps_nn
        have h2 : τ ≤ eps_s := by simpa [eps_s] using mul_le_mul_of_nonneg_right hpow1 hτ_pos.le
        nlinarith only [hpow_step, h1, h2, hα_ge1, heps_nn]
      have hlo_err : ∀ w, A ≤ w → w ≤ Umax →
          w * (P_lo.val w - bandDensity B (A_k k) (B_k k) w) -
          (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
            (Real.log (q : ℝ) / (q : ℝ)) *
              (P_lo.val (w - Real.log (q : ℝ) / Real.log B) -
                bandDensity B (A_k k) (B_k k) (w - Real.log (q : ℝ) / Real.log B)) +
          M_b * R_err ≤ A * τ := by
        intro w hwA hwU
        have hBw2 : 2 ≤ B ^ w :=
          (le_max_left 2 _).trans (hBδ.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hB2]) (by linarith only [hwA, hδ₀_le, hA0])))
        have hvol := (abs_le.mp (hCD (A_n := A_k k) (B_n := B_k k) hB2 (hA0.le.trans hwA) hBw2)).1
        have herr := herr_profile P_lo (by linarith only [le_max_left P_lo.bound P_hi.bound])
          (by linarith only [le_max_left P_lo.lip P_hi.lip]) w hwA hwU
        have hsubw := hsub w hwA hwU
        have hsum_eq :
            (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
              (Real.log (q : ℝ) / (q : ℝ)) * P_lo.val (w - Real.log (q : ℝ) / Real.log B) -
            (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
              (Real.log (q : ℝ) / (q : ℝ)) * bandDensity B (A_k k) (B_k k) (w - Real.log (q : ℝ) / Real.log B) =
            (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
              (Real.log (q : ℝ) / (q : ℝ)) *
                (P_lo.val (w - Real.log (q : ℝ) / Real.log B) -
                  bandDensity B (A_k k) (B_k k) (w - Real.log (q : ℝ) / Real.log B)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
        have habs_le_r :
            bandOp A P_lo.anti w -
              (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
                (Real.log (q : ℝ) / (q : ℝ)) * P_lo.val (w - Real.log (q : ℝ) / Real.log B) ≤
            |(1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
                (Real.log (q : ℝ) / (q : ℝ)) * P_lo.val (w - Real.log (q : ℝ) / Real.log B) -
              bandOp A P_lo.anti w| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith only [hvol, herr, hsubw, hsum_eq, habs_le_r]
      have hhi_err : ∀ w, A ≤ w → w ≤ Umax →
          w * (bandDensity B (A_k k) (B_k k) w - P_hi.val w) -
          (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
            (Real.log (q : ℝ) / (q : ℝ)) *
              (bandDensity B (A_k k) (B_k k) (w - Real.log (q : ℝ) / Real.log B) -
                P_hi.val (w - Real.log (q : ℝ) / Real.log B)) +
          M_b * R_err ≤ A * τ := by
        intro w hwA hwU
        have hBw2 : 2 ≤ B ^ w :=
          (le_max_left 2 _).trans (hBδ.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hB2]) (by linarith only [hwA, hδ₀_le, hA0])))
        have hvol := (abs_le.mp (hCD (A_n := A_k k) (B_n := B_k k) hB2 (hA0.le.trans hwA) hBw2)).2
        have herr := herr_profile P_hi (by linarith only [le_max_right P_lo.bound P_hi.bound])
          (by linarith only [le_max_right P_lo.lip P_hi.lip]) w hwA hwU
        have hsupw := hsup w hwA hwU
        have hsum_eq :
            (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
              (Real.log (q : ℝ) / (q : ℝ)) * bandDensity B (A_k k) (B_k k) (w - Real.log (q : ℝ) / Real.log B) -
            (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
              (Real.log (q : ℝ) / (q : ℝ)) * P_hi.val (w - Real.log (q : ℝ) / Real.log B) =
            (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
              (Real.log (q : ℝ) / (q : ℝ)) *
                (bandDensity B (A_k k) (B_k k) (w - Real.log (q : ℝ) / Real.log B) -
                  P_hi.val (w - Real.log (q : ℝ) / Real.log B)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
        have habs_le_r :
            (1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
                (Real.log (q : ℝ) / (q : ℝ)) * P_hi.val (w - Real.log (q : ℝ) / Real.log B) -
              bandOp A P_hi.anti w ≤
            |(1 / Real.log B) * ∑ q ∈ (⌊B ^ w⌋₊).primesLE.filter (fun q => ¬ (A_k k < q ∧ q ≤ B_k k)),
                (Real.log (q : ℝ) / (q : ℝ)) * P_hi.val (w - Real.log (q : ℝ) / Real.log B) -
              bandOp A P_hi.anti w| := le_abs_self _
        linarith only [hvol, herr, hsupw, hsum_eq, habs_le_r]
      have hclo := shell_contraction_lo P_lo hA0 hΔ_pos hB2 hδ₀_pos hδ₀_le hhi_A
        (min_le_left _ _) hhi_step (by linarith only [le_max_left P_lo.bound P_hi.bound])
        hMb_pos heps_nn hτ_pos hwt_Δ hwt_full hwt_tail hlo_err (fun v h1 h2 => (ih v h1 h2).1)
      have hchi := shell_contraction_hi P_hi hA0 hΔ_pos hB2 hδ₀_pos hδ₀_le hhi_A
        (min_le_left _ _) hhi_step (by linarith only [le_max_right P_lo.bound P_hi.bound])
        hMb_pos heps_nn hτ_pos hwt_Δ hwt_full hwt_tail hhi_err (fun v h1 h2 => (ih v h1 h2).2)
      intro u hu1 hu2
      by_cases hle : u ≤ hi_s
      · have hprev := ih u hu1 hle
        have hgrow : eps_s ≤ (2 * α + 1) ^ (s + 1) * τ := by
          have h1 : (1 : ℝ) ≤ 2 * α + 1 := by linarith only [hα_ge1]
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * α + 1) ^ s)
          rw [mul_one, ← pow_succ] at h2
          exact mul_le_mul_of_nonneg_right h2 hτ_pos.le
        exact ⟨by linarith only [hprev.1, hgrow], by linarith only [hprev.2, hgrow]⟩
      · exact ⟨by linarith only [hclo u (le_of_not_ge hle) hu2, hstep_grow],
               by linarith only [hchi u (le_of_not_ge hle) hu2, hstep_grow]⟩
  intro u hu1 hu2
  have hcover : Umax ≤ A + (K_steps : ℝ) * Δ := by
    have h1 := (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil (Umax / Δ))
    linarith only [h1, hA0]
  have hres := hshell K_steps u (by linarith only [hu1, hδ₀_le, hA0]) (by rwa [min_eq_left hcover])
  have herr_le : (2 * α + 1) ^ K_steps * τ ≤ η := by
    have hpow_le : (2 * α + 1) ^ K_steps ≤ scaleK := by
      simp only [scaleK, pow_succ]
      nlinarith only [hα_ge1, pow_nonneg (by linarith only [hα_ge1] : (0 : ℝ) ≤ 2 * α + 1) K_steps]
    have h1 := mul_le_mul_of_nonneg_right hpow_le hτ_pos.le
    have h2 : scaleK * τ = η / 8 := by simp only [τ]; field_simp [hscaleK_pos.ne']
    linarith only [h1, h2, hη]
  exact ⟨by linarith only [hres.1, herr_le], by linarith only [hres.2, herr_le]⟩

noncomputable def mkLinearLower {A Umax : ℝ} (hA0 : 0 < A) (P : VolterraProfile A Umax)
    (epsMax : ℝ) (heps : 0 ≤ epsMax) : VolterraProfile A Umax where
  val := fun u => P.val u - (2 * epsMax / A ^ 2) * u
  anti := fun u => P.anti u - (epsMax / A ^ 2) * u ^ 2
  lip := P.lip + 2 * epsMax / A ^ 2
  bound := P.bound + (2 * epsMax / A ^ 2) * max 0 Umax
  lip_nonneg := by have := P.lip_nonneg; positivity
  bound_nonneg := by have := P.bound_nonneg; positivity
  anti_zero := by simp [P.anti_zero]
  val_bound := fun u hu0 huU => by
    have hvb := P.val_bound u hu0 huU
    have hC : 0 ≤ 2 * epsMax / A ^ 2 := by positivity
    have hle : u ≤ max 0 Umax := huU.trans (le_max_right _ _)
    calc |P.val u - (2 * epsMax / A ^ 2) * u|
        ≤ |P.val u| + |(2 * epsMax / A ^ 2) * u| := abs_sub _ _
      _ = |P.val u| + (2 * epsMax / A ^ 2) * u := by rw [abs_of_nonneg (mul_nonneg hC hu0)]
      _ ≤ P.bound + (2 * epsMax / A ^ 2) * max 0 Umax := by nlinarith only [hvb, hC, hle]
  val_lip := fun u v hu0 huU hv0 hvU => by
    have hvl := P.val_lip u v hu0 huU hv0 hvU
    have hC : 0 ≤ 2 * epsMax / A ^ 2 := by positivity
    have heq : (P.val u - (2 * epsMax / A ^ 2) * u) - (P.val v - (2 * epsMax / A ^ 2) * v) =
        (P.val u - P.val v) - (2 * epsMax / A ^ 2) * (u - v) := by ring
    rw [heq]
    calc |(P.val u - P.val v) - (2 * epsMax / A ^ 2) * (u - v)|
        ≤ |P.val u - P.val v| + |(2 * epsMax / A ^ 2) * (u - v)| := abs_sub _ _
      _ = |P.val u - P.val v| + (2 * epsMax / A ^ 2) * |u - v| := by
          rw [abs_mul, abs_of_nonneg hC]
      _ ≤ (P.lip + 2 * epsMax / A ^ 2) * |u - v| := by nlinarith only [hvl, abs_nonneg (u - v)]
  anti_approx := fun a b ha0 hab hbU => by
    have ha := P.anti_approx a b ha0 hab hbU
    have hC : 0 ≤ epsMax / A ^ 2 := by positivity
    have heq : (P.anti b - (epsMax / A ^ 2) * b ^ 2) - (P.anti a - (epsMax / A ^ 2) * a ^ 2) -
        (b - a) * (P.val a - (2 * epsMax / A ^ 2) * a) =
        (P.anti b - P.anti a - (b - a) * P.val a) - (epsMax / A ^ 2) * (b - a) ^ 2 := by ring
    rw [heq]
    calc |(P.anti b - P.anti a - (b - a) * P.val a) - (epsMax / A ^ 2) * (b - a) ^ 2|
        ≤ |P.anti b - P.anti a - (b - a) * P.val a| + |(epsMax / A ^ 2) * (b - a) ^ 2| := abs_sub _ _
      _ = |P.anti b - P.anti a - (b - a) * P.val a| + (epsMax / A ^ 2) * (b - a) ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg hC (sq_nonneg _))]
      _ ≤ (P.lip + 2 * epsMax / A ^ 2) * (b - a) ^ 2 := by
          have h2e : (P.lip + 2 * epsMax / A ^ 2) * (b - a) ^ 2 =
              P.lip * (b - a) ^ 2 + 2 * ((epsMax / A ^ 2) * (b - a) ^ 2) := by ring
          nlinarith only [ha, hC, sq_nonneg (b - a), h2e]

noncomputable def mkLinearUpper {A Umax : ℝ} (hA0 : 0 < A) (P : VolterraProfile A Umax)
    (epsMax : ℝ) (heps : 0 ≤ epsMax) : VolterraProfile A Umax where
  val := fun u => P.val u + (2 * epsMax / A ^ 2) * u
  anti := fun u => P.anti u + (epsMax / A ^ 2) * u ^ 2
  lip := P.lip + 2 * epsMax / A ^ 2
  bound := P.bound + (2 * epsMax / A ^ 2) * max 0 Umax
  lip_nonneg := by have := P.lip_nonneg; positivity
  bound_nonneg := by have := P.bound_nonneg; positivity
  anti_zero := by simp [P.anti_zero]
  val_bound := fun u hu0 huU => by
    have hvb := P.val_bound u hu0 huU
    have hC : 0 ≤ 2 * epsMax / A ^ 2 := by positivity
    have hle : u ≤ max 0 Umax := huU.trans (le_max_right _ _)
    calc |P.val u + (2 * epsMax / A ^ 2) * u|
        ≤ |P.val u| + |(2 * epsMax / A ^ 2) * u| := abs_add_le _ _
      _ = |P.val u| + (2 * epsMax / A ^ 2) * u := by rw [abs_of_nonneg (mul_nonneg hC hu0)]
      _ ≤ P.bound + (2 * epsMax / A ^ 2) * max 0 Umax := by nlinarith only [hvb, hC, hle]
  val_lip := fun u v hu0 huU hv0 hvU => by
    have hvl := P.val_lip u v hu0 huU hv0 hvU
    have hC : 0 ≤ 2 * epsMax / A ^ 2 := by positivity
    have heq : (P.val u + (2 * epsMax / A ^ 2) * u) - (P.val v + (2 * epsMax / A ^ 2) * v) =
        (P.val u - P.val v) + (2 * epsMax / A ^ 2) * (u - v) := by ring
    rw [heq]
    calc |(P.val u - P.val v) + (2 * epsMax / A ^ 2) * (u - v)|
        ≤ |P.val u - P.val v| + |(2 * epsMax / A ^ 2) * (u - v)| := abs_add_le _ _
      _ = |P.val u - P.val v| + (2 * epsMax / A ^ 2) * |u - v| := by
          rw [abs_mul, abs_of_nonneg hC]
      _ ≤ (P.lip + 2 * epsMax / A ^ 2) * |u - v| := by nlinarith only [hvl, abs_nonneg (u - v)]
  anti_approx := fun a b ha0 hab hbU => by
    have ha := P.anti_approx a b ha0 hab hbU
    have hC : 0 ≤ epsMax / A ^ 2 := by positivity
    have heq : (P.anti b + (epsMax / A ^ 2) * b ^ 2) - (P.anti a + (epsMax / A ^ 2) * a ^ 2) -
        (b - a) * (P.val a + (2 * epsMax / A ^ 2) * a) =
        (P.anti b - P.anti a - (b - a) * P.val a) + (epsMax / A ^ 2) * (b - a) ^ 2 := by ring
    rw [heq]
    calc |(P.anti b - P.anti a - (b - a) * P.val a) + (epsMax / A ^ 2) * (b - a) ^ 2|
        ≤ |P.anti b - P.anti a - (b - a) * P.val a| + |(epsMax / A ^ 2) * (b - a) ^ 2| := abs_add_le _ _
      _ = |P.anti b - P.anti a - (b - a) * P.val a| + (epsMax / A ^ 2) * (b - a) ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg hC (sq_nonneg _))]
      _ ≤ (P.lip + 2 * epsMax / A ^ 2) * (b - a) ^ 2 := by
          have h2e : (P.lip + 2 * epsMax / A ^ 2) * (b - a) ^ 2 =
              P.lip * (b - a) ^ 2 + 2 * ((epsMax / A ^ 2) * (b - a) ^ 2) := by ring
          nlinarith only [ha, hC, sq_nonneg (b - a), h2e]

theorem mkLinearLower_sub {A Umax : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (P : VolterraProfile A Umax)
    {epsMax : ℝ} (heps : 0 ≤ epsMax)
    (hdef : ∀ u, A ≤ u → u ≤ Umax → |u * P.val u - bandOp A P.anti u| ≤ epsMax) :
    ∀ u, A ≤ u → u ≤ Umax →
      u * (mkLinearLower hA0 P epsMax heps).val u ≤
        bandOp A (mkLinearLower hA0 P epsMax heps).anti u := by
  intro u huA huU
  have hd := (abs_le.mp (hdef u huA huU)).2
  have hhole : (max 0 (u - 1)) ^ 2 ≤ (max 0 (u - A)) ^ 2 := by
    have h1 : max 0 (u - 1) ≤ max 0 (u - A) := max_le_max_left 0 (by linarith only [hA1])
    nlinarith only [h1, le_max_left 0 (u - 1)]
  have hC : 0 ≤ epsMax / A ^ 2 := by positivity
  have hv2 : A ^ 2 ≤ u ^ 2 := by nlinarith only [hA0, huA]
  have heps_le : epsMax ≤ (epsMax / A ^ 2) * u ^ 2 := by
    have h1 : (epsMax / A ^ 2) * A ^ 2 = epsMax := by field_simp [hA0.ne']
    nlinarith only [h1, hv2, hC]
  have h2u : u * (2 * epsMax / A ^ 2 * u) = 2 * (epsMax / A ^ 2 * u ^ 2) := by ring
  simp only [mkLinearLower, bandOp] at hd ⊢
  nlinarith only [hd, heps_le, h2u, mul_le_mul_of_nonneg_left hhole hC]

theorem mkLinearUpper_sup {A Umax : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (P : VolterraProfile A Umax)
    {epsMax : ℝ} (heps : 0 ≤ epsMax)
    (hdef : ∀ u, A ≤ u → u ≤ Umax → |u * P.val u - bandOp A P.anti u| ≤ epsMax) :
    ∀ u, A ≤ u → u ≤ Umax →
      bandOp A (mkLinearUpper hA0 P epsMax heps).anti u ≤
        u * (mkLinearUpper hA0 P epsMax heps).val u := by
  intro u huA huU
  have hd := (abs_le.mp (hdef u huA huU)).1
  have hhole : (max 0 (u - 1)) ^ 2 ≤ (max 0 (u - A)) ^ 2 := by
    have h1 : max 0 (u - 1) ≤ max 0 (u - A) := max_le_max_left 0 (by linarith only [hA1])
    nlinarith only [h1, le_max_left 0 (u - 1)]
  have hC : 0 ≤ epsMax / A ^ 2 := by positivity
  have hv2 : A ^ 2 ≤ u ^ 2 := by nlinarith only [hA0, huA]
  have heps_le : epsMax ≤ (epsMax / A ^ 2) * u ^ 2 := by
    have h1 : (epsMax / A ^ 2) * A ^ 2 = epsMax := by field_simp [hA0.ne']
    nlinarith only [h1, hv2, hC]
  have h2u : u * (2 * epsMax / A ^ 2 * u) = 2 * (epsMax / A ^ 2 * u ^ 2) := by ring
  simp only [mkLinearUpper, bandOp] at hd ⊢
  nlinarith only [hd, heps_le, h2u, mul_le_mul_of_nonneg_left hhole hC]

theorem mkLinearLower_val {A Umax : ℝ} (hA0 : 0 < A) (P : VolterraProfile A Umax)
    (epsMax : ℝ) (heps : 0 ≤ epsMax) (u : ℝ) :
    (mkLinearLower hA0 P epsMax heps).val u = P.val u - (2 * epsMax / A ^ 2) * u := by rfl

theorem mkLinearUpper_val {A Umax : ℝ} (hA0 : 0 < A) (P : VolterraProfile A Umax)
    (epsMax : ℝ) (heps : 0 ≤ epsMax) (u : ℝ) :
    (mkLinearUpper hA0 P epsMax heps).val u = P.val u + (2 * epsMax / A ^ 2) * u := by rfl

end GranvilleLumley.VolterraComparison
