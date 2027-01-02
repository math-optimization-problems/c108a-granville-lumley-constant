module

public import GranvilleLumley.CRTInterchange
public import GranvilleLumley.MertensBand
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Order.LiminfLimsup

public section

namespace GranvilleLumley.SelbergUpperBound

open Filter Finset ArithmeticFunction
open scoped BigOperators Nat Topology ArithmeticFunction.Moebius

private lemma log_succ_le_harmonic (z : ℕ) :
    Real.log ((z + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hIcc : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : z + 1 ∉ Finset.Icc 1 z := by simp
    rw [hIcc, Finset.sum_insert hnm]
    have hz1_pos : (0 : ℝ) < (z + 1 : ℕ) := by positivity
    have hz2_pos : (0 : ℝ) < (z + 2 : ℕ) := by positivity
    have hstep : Real.log ((z + 2 : ℕ) : ℝ) - Real.log ((z + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((z + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hz2_pos.ne' hz1_pos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hz2_pos hz1_pos)
      have halg : ((z + 2 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((z + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hz1_pos.ne']; ring
      linarith
    linarith

private lemma sum_smooth_recip_le_euler (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (M : ℕ) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ S), (1 : ℝ) / (m : ℝ) ≤
      ∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
        Nat.primeFactors_eq_empty, Finset.mem_singleton] at hm ⊢
      rcases hm.2 with h0 | h1
      · omega
      · exact h1
    calc ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ ∅), (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    let T_s := (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ s)
    let T_ps := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ insert p s)
    have hmap : ∑ m ∈ T_ps, (1 : ℝ) / (m : ℝ) ≤
        (∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ e) *
          (∑ k ∈ T_s, (1 : ℝ) / (k : ℝ)) := by
      rw [Finset.sum_mul_sum]
      let f : ℕ → ℕ × ℕ := fun m => (m.factorization p, m / p ^ (m.factorization p))
      have hmem : ∀ m ∈ T_ps, f m ∈ Finset.range (M + 1) ×ˢ T_s := by
        intro m hm
        simp only [T_ps, Finset.mem_filter, Finset.mem_Icc] at hm
        have hm_pos : 0 < m := by omega
        have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
        have hk_pos : 0 < m / p ^ (m.factorization p) :=
          Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) (pow_pos hp.pos _)
        have hk_le : m / p ^ (m.factorization p) ≤ M :=
          (Nat.div_le_self m _).trans hm.1.2
        have he_lt : m.factorization p < M + 1 := by
          have hpow : 2 ^ (m.factorization p) ≤ m :=
            (Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd hm_pos hdvd)
          have hlt : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
          omega
        have hk_pf : (m / p ^ (m.factorization p)).primeFactors ⊆ s := by
          intro q hq
          have hq_mem := Nat.mem_primeFactors.mp hq
          have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hq_mem.1, hq_mem.2.1.trans (Nat.div_dvd_of_dvd hdvd), hm_pos.ne'⟩
          have hq_ins := hm.2 hqm
          rcases Finset.mem_insert.mp hq_ins with hqeq | hqs
          · exfalso
            rw [hqeq] at hq_mem
            have hnotdvd : ¬ (p ∣ m / p ^ (m.factorization p)) := by
              intro hpd
              have hpow1 : p ^ (m.factorization p + 1) ∣ m := by
                rw [pow_succ]
                have hmul := mul_dvd_mul_left (p ^ (m.factorization p)) hpd
                rwa [Nat.mul_div_cancel' hdvd] at hmul
              have hle := (hp.pow_dvd_iff_le_factorization hm_pos.ne').mp hpow1
              omega
            exact hnotdvd hq_mem.2.1
          · exact hqs
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hk_pf⟩⟩
      have hinj : Set.InjOn f (T_ps : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        simp only [f, Prod.mk.injEq] at heq
        have h1 : p ^ (m₁.factorization p) * (m₁ / p ^ (m₁.factorization p)) = m₁ :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ p)
        have h2 : p ^ (m₂.factorization p) * (m₂ / p ^ (m₂.factorization p)) = m₂ :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ p)
        rw [← h1, ← h2]
        rw [heq.2, heq.1]
      have hterm : ∀ m ∈ T_ps, (1 : ℝ) / (m : ℝ) =
          ((1 : ℝ) / (p : ℝ)) ^ (f m).1 * ((1 : ℝ) / ((f m).2 : ℝ)) := by
        intro m _
        have hmul : m = p ^ (m.factorization p) * (m / p ^ (m.factorization p)) :=
          (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
        conv_lhs => rw [hmul]
        simp only [f, Nat.cast_mul, Nat.cast_pow, one_div_pow, one_div_mul_one_div]
      calc ∑ m ∈ T_ps, (1 : ℝ) / (m : ℝ)
          = ∑ m ∈ T_ps, (((1 : ℝ) / (p : ℝ)) ^ (f m).1 * ((1 : ℝ) / ((f m).2 : ℝ))) :=
            Finset.sum_congr rfl hterm
        _ = ∑ x ∈ T_ps.image f, (((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ))) :=
            (Finset.sum_image (f := fun x : ℕ × ℕ => ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)))
              (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ x ∈ Finset.range (M + 1) ×ˢ T_s,
              (((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
              fun _ _ _ => by positivity
        _ = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ T_s,
              (((1 : ℝ) / (p : ℝ)) ^ i * ((1 : ℝ) / (j : ℝ))) :=
            Finset.sum_product' (Finset.range (M + 1)) T_s
              (fun i j => ((1 : ℝ) / (p : ℝ)) ^ i * ((1 : ℝ) / (j : ℝ)))
    have hgeom : ∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤
        (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hr_ne : (1 : ℝ) / (p : ℝ) ≠ 1 := hr_lt.ne
      rw [geom_sum_eq hr_ne]
      have h1r_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
      rw [show ((1 : ℝ) / (p : ℝ)) ^ (M + 1) - 1 = -(1 - ((1 : ℝ) / (p : ℝ)) ^ (M + 1)) by ring,
        show (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) by ring,
        neg_div_neg_eq, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)) (M + 1)]) h1r_pos.le
    have hgeom_nn : 0 ≤ ∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ e :=
      Finset.sum_nonneg fun _ _ => by positivity
    have heul_nn : 0 ≤ ∏ q ∈ s, (1 - (1 : ℝ) / (q : ℝ))⁻¹ :=
      Finset.prod_nonneg fun q hq => by
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hs q hq).two_le
        exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
    exact hmap.trans (mul_le_mul hgeom (ih hs) (Finset.sum_nonneg fun _ _ => by positivity)
      (inv_nonneg.mpr (by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        rw [sub_nonneg, div_le_one (by linarith)]; linarith)))

private lemma selberg_G_ge_log (z : ℕ) :
    Real.log ((z + 1 : ℕ) : ℝ) ≤
      ∑ r ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (Nat.totient r : ℝ) := by
  let D := (Finset.Icc 1 z).filter Squarefree
  have hrad_mem : ∀ n ∈ Finset.Icc 1 z, (∏ q ∈ n.primeFactors, q) ∈ D := by
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hprod_dvd : (∏ q ∈ n.primeFactors, q) ∣ n := Nat.prod_primeFactors_dvd n
    have hprod_pos : 0 < ∏ q ∈ n.primeFactors, q :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    have hsq : Squarefree (∏ q ∈ n.primeFactors, q) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hpmem : p ∈ n.primeFactors := by
        have hd : p ∣ ∏ q ∈ n.primeFactors, q := dvd_trans (dvd_mul_left p p) hpp
        obtain ⟨q, hqm, hpq⟩ := hp.prime.exists_mem_finset_dvd hd
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
        rwa [heq]
      rw [← Finset.mul_prod_erase _ _ hpmem] at hpp
      have hd2 : p ∣ ∏ q ∈ n.primeFactors.erase p, q :=
        (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
      obtain ⟨q, hqm, hpq⟩ := hp.prime.exists_mem_finset_dvd hd2
      have hne : q ≠ p := (Finset.mem_erase.mp hqm).1
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hqm).2
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos,
      (Nat.le_of_dvd hn_pos hprod_dvd).trans (Finset.mem_Icc.mp hn).2⟩, hsq⟩
  have hpart : ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) =
      ∑ r ∈ D, ∑ n ∈ (Finset.Icc 1 z).filter (fun n => ∏ q ∈ n.primeFactors, q = r),
        (1 : ℝ) / (n : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to hrad_mem _).symm
  have hfiber : ∀ r ∈ D,
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => ∏ q ∈ n.primeFactors, q = r), (1 : ℝ) / (n : ℝ) ≤
      (1 : ℝ) / (Nat.totient r : ℝ) := by
    intro r hr
    have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hr_sq : Squarefree r := (Finset.mem_filter.mp hr).2
    have hr_eq : ∏ q ∈ r.primeFactors, q = r := Nat.prod_primeFactors_of_squarefree hr_sq
    have hr_primes : ∀ q ∈ r.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
    have hphi_eq : (1 : ℝ) / (Nat.totient r : ℝ) =
        ((1 : ℝ) / (r : ℝ)) * ∏ q ∈ r.primeFactors, (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
      have hd := GranvilleLumley.CRTInterchange.div_totient_eq_prod_primes r.primeFactors hr_primes
      rw [hr_eq] at hd
      have hr_r : (0 : ℝ) < r := by exact_mod_cast hr_pos
      have htot_r : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.mpr hr_pos
      rw [← hd]; field_simp [hr_r.ne', htot_r.ne']
    rw [hphi_eq]
    let fib := (Finset.Icc 1 z).filter (fun n => ∏ q ∈ n.primeFactors, q = r)
    let smooth := (Finset.Icc 1 z).filter (fun m => m.primeFactors ⊆ r.primeFactors)
    have hsub : fib.image (fun n => n / r) ⊆ smooth := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      simp only [fib, Finset.mem_filter, Finset.mem_Icc] at hn
      have hrdvd : r ∣ n := hn.2 ▸ Nat.prod_primeFactors_dvd n
      have hm_pos : 0 < n / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrdvd) hr_pos
      have hm_le : n / r ≤ z := (Nat.div_le_self n r).trans hn.1.2
      have hmpf : (n / r).primeFactors ⊆ r.primeFactors := by
        intro q hq
        have hqm := Nat.mem_primeFactors.mp hq
        have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hqm.1, hqm.2.1.trans (Nat.div_dvd_of_dvd hrdvd), by omega⟩
        have hq_dvd_r : q ∣ r := by
          rw [← hn.2]
          exact Finset.dvd_prod_of_mem _ hqn
        exact Nat.mem_primeFactors.mpr ⟨hqm.1, hq_dvd_r, hr_pos.ne'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hmpf⟩
    have hinj : Set.InjOn (fun n => n / r) (fib : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      have h1 : r ∣ n₁ := (Finset.mem_filter.mp hn₁).2 ▸ Nat.prod_primeFactors_dvd n₁
      have h2 : r ∣ n₂ := (Finset.mem_filter.mp hn₂).2 ▸ Nat.prod_primeFactors_dvd n₂
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    have hsum_eq : ∑ n ∈ fib, (1 : ℝ) / (n : ℝ) =
        ((1 : ℝ) / (r : ℝ)) * ∑ m ∈ fib.image (fun n => n / r), (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hrdvd : r ∣ n := (Finset.mem_filter.mp hn).2 ▸ Nat.prod_primeFactors_dvd n
      have hmul : n = r * (n / r) := (Nat.mul_div_cancel' hrdvd).symm
      conv_lhs => rw [hmul]
      rw [Nat.cast_mul, one_div_mul_one_div]
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_smooth_recip_le_euler r.primeFactors hr_primes z)
  exact (log_succ_le_harmonic z).trans (by rw [hpart]; exact Finset.sum_le_sum hfiber)

private lemma card_multiples_Icc_sub_le (x : ℤ) (y m : ℕ) (hm : 0 < m) :
    |(((Finset.Icc x (x + (y : ℤ))).filter (fun n => (m : ℤ) ∣ n)).card : ℝ) -
      ((y + 1 : ℕ) : ℝ) / (m : ℝ)| ≤ 1 := by
  let a : ℤ := (x - 1) / (m : ℤ)
  let b : ℤ := (x + (y : ℤ)) / (m : ℤ)
  have hm_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hab : a ≤ b := Int.ediv_le_ediv hm_z (by omega)
  have hbij : ((Finset.Icc x (x + (y : ℤ))).filter (fun n => (m : ℤ) ∣ n)).card =
      (Finset.Icc (a + 1) b).card := by
    refine Finset.card_bij (fun n _ => n / (m : ℤ)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨k, rfl⟩ := hn.2
      rw [Int.mul_ediv_cancel_left k hm_z.ne']
      constructor
      · have hlt : a * (m : ℤ) < (m : ℤ) * k := by
          have := Int.ediv_mul_le (x - 1) hm_z.ne'
          linarith [hn.1.1]
        have : a < k := by nlinarith
        omega
      · have hle : (m : ℤ) * k ≤ x + (y : ℤ) := hn.1.2
        have := Int.ediv_le_ediv hm_z hle
        rwa [Int.mul_ediv_cancel_left k hm_z.ne'] at this
    · intro n₁ hn₁ n₂ hn₂ heq
      obtain ⟨k₁, rfl⟩ := (Finset.mem_filter.mp hn₁).2
      obtain ⟨k₂, rfl⟩ := (Finset.mem_filter.mp hn₂).2
      rw [Int.mul_ediv_cancel_left k₁ hm_z.ne', Int.mul_ediv_cancel_left k₂ hm_z.ne'] at heq
      rw [heq]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨(m : ℤ) * k, ?_, Int.mul_ediv_cancel_left k hm_z.ne'⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · have h1 : x - 1 < (a + 1) * (m : ℤ) := by
          have := Int.lt_ediv_add_one_mul_self (x - 1) hm_z
          exact this
        have h2 : (a + 1) * (m : ℤ) ≤ k * (m : ℤ) := mul_le_mul_of_nonneg_right hk.1 hm_z.le
        linarith
      · have h1 : k * (m : ℤ) ≤ b * (m : ℤ) := mul_le_mul_of_nonneg_right hk.2 hm_z.le
        have h2 : b * (m : ℤ) ≤ x + (y : ℤ) := Int.ediv_mul_le (x + (y : ℤ)) hm_z.ne'
        linarith
  have hcard_z : (((Finset.Icc (a + 1) b).card : ℕ) : ℤ) = b - a := by
    rw [Int.card_Icc]; omega
  have hcard_r : (((Finset.Icc x (x + (y : ℤ))).filter (fun n => (m : ℤ) ∣ n)).card : ℝ) =
      (b : ℝ) - (a : ℝ) := by
    rw [hbij]; exact_mod_cast hcard_z
  rw [hcard_r]
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ha1 : (a : ℝ) * (m : ℝ) ≤ (x : ℝ) - 1 := by exact_mod_cast Int.ediv_mul_le (x - 1) hm_z.ne'
  have ha2 : (x : ℝ) - 1 < ((a : ℝ) + 1) * (m : ℝ) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self (x - 1) hm_z
  have hb1 : (b : ℝ) * (m : ℝ) ≤ (x : ℝ) + (y : ℝ) := by
    exact_mod_cast Int.ediv_mul_le (x + (y : ℤ)) hm_z.ne'
  have hb2 : (x : ℝ) + (y : ℝ) < ((b : ℝ) + 1) * (m : ℝ) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self (x + (y : ℤ)) hm_z
  have hmul_bd : |(((b : ℝ) - (a : ℝ)) - ((y + 1 : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ)| ≤ (m : ℝ) := by
    have halg : (((b : ℝ) - (a : ℝ)) - ((y + 1 : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ) =
        (b : ℝ) * (m : ℝ) - (a : ℝ) * (m : ℝ) - ((y : ℝ) + 1) := by
      push_cast; field_simp [hm_r.ne']
    rw [halg, abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hm_r] at hmul_bd
  exact le_of_mul_le_mul_right (by linarith) hm_r

theorem selberg_coprimeCount_le {p z y : ℕ} (hz : 2 ≤ z) (hzp : z ≤ p) (x : ℤ) :
    (GranvilleLumley.CRTInterchange.coprimeCount (GranvilleLumley.CRTInterchange.primorial p) x y : ℝ) ≤
      ((y + 1 : ℕ) : ℝ) / Real.log ((z + 1 : ℕ) : ℝ) + (z : ℝ) ^ 4 := by
  classical
  let N := GranvilleLumley.CRTInterchange.primorial p
  let D := (Finset.Icc 1 z).filter Squarefree
  have h1D : 1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one⟩
  have hD_pos : ∀ d ∈ D, 0 < d := fun d hd => (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hD_dvd_N : ∀ d ∈ D, d ∣ N := by
    intro d hd
    have hdsq : Squarefree d := (Finset.mem_filter.mp hd).2
    have hd_le : d ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    rw [← Nat.prod_primeFactors_of_squarefree hdsq]
    dsimp only [N]
    rw [GranvilleLumley.CRTInterchange.primorial_def]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun q hq => ?_
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ≤ d := Nat.le_of_dvd (hD_pos d hd) (Nat.dvd_of_mem_primeFactors hq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩
  let G : ℝ := ∑ r ∈ D, (1 : ℝ) / (Nat.totient r : ℝ)
  have hG_ge : Real.log ((z + 1 : ℕ) : ℝ) ≤ G := selberg_G_ge_log z
  have hlogz_pos : 0 < Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < z + 1))
  have hG_pos : 0 < G := lt_of_lt_of_le hlogz_pos hG_ge
  let Y : ℕ → ℝ := fun r => (μ r : ℝ) / (G * (Nat.totient r : ℝ))
  let lam : ℕ → ℝ := fun d => (d : ℝ) * ∑ r ∈ D.filter (fun r => d ∣ r), (μ (r / d) : ℝ) * Y r
  have hmob : ∀ s ∈ D, ∑ d ∈ D.filter (fun d => s ∣ d), lam d / (d : ℝ) = Y s := by
    intro s hs
    have hstep1 : ∑ d ∈ D.filter (fun d => s ∣ d), lam d / (d : ℝ) =
        ∑ d ∈ D.filter (fun d => s ∣ d), ∑ r ∈ D.filter (fun r => d ∣ r), (μ (r / d) : ℝ) * Y r := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_r : (d : ℝ) ≠ 0 := by exact_mod_cast (hD_pos d (Finset.mem_filter.mp hd).1).ne'
      simp only [lam]; field_simp [hd_r]
    rw [hstep1]
    have hswap :
        ∑ d ∈ D.filter (fun d => s ∣ d), ∑ r ∈ D.filter (fun r => d ∣ r), (μ (r / d) : ℝ) * Y r =
        ∑ r ∈ D.filter (fun r => s ∣ r), Y r *
          (∑ d ∈ D.filter (fun d => s ∣ d ∧ d ∣ r), (μ (r / d) : ℝ)) := by
      calc ∑ d ∈ D.filter (fun d => s ∣ d), ∑ r ∈ D.filter (fun r => d ∣ r), (μ (r / d) : ℝ) * Y r
          = ∑ d ∈ D, ∑ r ∈ D, if s ∣ d ∧ d ∣ r then (μ (r / d) : ℝ) * Y r else 0 := by
              conv_lhs => rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun d _ => ?_
              by_cases hsd : s ∣ d
              · simp only [hsd, true_and, ↓reduceIte]
                conv_lhs => rw [Finset.sum_filter]
              · simp [hsd]
        _ = ∑ r ∈ D, ∑ d ∈ D, if s ∣ d ∧ d ∣ r then (μ (r / d) : ℝ) * Y r else 0 := Finset.sum_comm
        _ = ∑ r ∈ D.filter (fun r => s ∣ r), Y r *
              (∑ d ∈ D.filter (fun d => s ∣ d ∧ d ∣ r), (μ (r / d) : ℝ)) := by
              conv_rhs => rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hsr : s ∣ r
              · simp only [hsr, ↓reduceIte, Finset.mul_sum]
                conv_rhs => rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
              · simp only [hsr, ↓reduceIte]
                refine Finset.sum_eq_zero fun d _ => ?_
                have : ¬ (s ∣ d ∧ d ∣ r) := fun h => hsr (h.1.trans h.2)
                simp [this]
    rw [hswap]
    have hinner : ∀ r ∈ D.filter (fun r => s ∣ r),
        ∑ d ∈ D.filter (fun d => s ∣ d ∧ d ∣ r), (μ (r / d) : ℝ) = if r = s then 1 else 0 := by
      intro r hr
      have hrD : r ∈ D := (Finset.mem_filter.mp hr).1
      have hsr : s ∣ r := (Finset.mem_filter.mp hr).2
      have hr_pos : 0 < r := hD_pos r hrD
      have hs_pos : 0 < s := hD_pos s hs
      have hbij : ∑ d ∈ D.filter (fun d => s ∣ d ∧ d ∣ r), (μ (r / d) : ℝ) =
          ∑ k ∈ (r / s).divisors, (μ k : ℝ) := by
        refine Finset.sum_bij (fun d _ => r / d) ?_ ?_ ?_ ?_
        · intro d hd
          have hdm := Finset.mem_filter.mp hd
          refine Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd hr_pos hsr) hs_pos).ne'⟩
          obtain ⟨a, ha⟩ := hdm.2.1
          obtain ⟨b, hb⟩ := hdm.2.2
          have hrd : r / d = b := by rw [hb]; exact Nat.mul_div_cancel_left b (hD_pos d hdm.1)
          have hrs : r / s = a * b := by
            rw [hb, ha, mul_assoc]; exact Nat.mul_div_cancel_left (a * b) hs_pos
          rw [hrd, hrs]; exact dvd_mul_left b a
        · intro d₁ hd₁ d₂ hd₂ heq
          have h1 : d₁ * (r / d₁) = r := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2.2
          have h2 : d₂ * (r / d₂) = r := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2.2
          have hq_pos : 0 < r / d₁ :=
            Nat.div_pos (Nat.le_of_dvd hr_pos (Finset.mem_filter.mp hd₁).2.2)
              (hD_pos d₁ (Finset.mem_filter.mp hd₁).1)
          have : d₁ * (r / d₁) = d₂ * (r / d₁) := by rw [h1, heq, h2]
          exact Nat.eq_of_mul_eq_mul_right hq_pos this
        · intro k hk
          have hkm := Nat.mem_divisors.mp hk
          have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm.1 (Nat.pos_of_ne_zero hkm.2)
          have hkr : k ∣ r := by
            have hd1 : k ∣ r / s := hkm.1
            exact hd1.trans (Nat.div_dvd_of_dvd hsr)
          let d := r / k
          have hdk : d * k = r := Nat.div_mul_cancel hkr
          have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hr_pos hkr) hk_pos
          have hd_dvd_r : d ∣ r := ⟨k, hdk.symm⟩
          have hs_dvd_d : s ∣ d := by
            obtain ⟨t, ht⟩ := hkm.1
            have : s * t * k = d * k := by
              rw [hdk]
              calc s * t * k = s * (k * t) := by ring
                _ = s * (r / s) := by rw [← ht]
                _ = r := Nat.mul_div_cancel' hsr
            exact ⟨t, (Nat.eq_of_mul_eq_mul_right hk_pos this).symm⟩
          have hdD : d ∈ D := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hd_pos, (Nat.le_of_dvd hr_pos hd_dvd_r).trans
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hrD).1).2⟩,
             Squarefree.squarefree_of_dvd hd_dvd_r (Finset.mem_filter.mp hrD).2⟩
          refine ⟨d, Finset.mem_filter.mpr ⟨hdD, hs_dvd_d, hd_dvd_r⟩, ?_⟩
          rw [← hdk, Nat.mul_div_cancel_left k hd_pos]
        · intro _ _; rfl
      rw [hbij]
      have hmz : ∑ k ∈ (r / s).divisors, (μ k : ℤ) = if r / s = 1 then 1 else 0 := by
        have h1 := congrArg (fun f : ArithmeticFunction ℤ => f (r / s)) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply] at h1
        simpa [ArithmeticFunction.one_apply] using h1
      have hmz_r : ∑ k ∈ (r / s).divisors, (μ k : ℝ) = if r / s = 1 then 1 else 0 := by
        exact_mod_cast hmz
      rw [hmz_r]
      have heq_iff : r / s = 1 ↔ r = s := by
        constructor
        · intro h; rw [← Nat.mul_div_cancel' hsr, h, mul_one]
        · rintro rfl; exact Nat.div_self hs_pos
      simp [heq_iff]
    rw [Finset.sum_congr rfl fun r hr => by rw [hinner r hr]]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_filter, hs, dvd_refl,
      and_self, ↓reduceIte]
  have hlam1 : lam 1 = 1 := by
    have h1 := hmob 1 h1D
    simp only [lam, Y, Nat.cast_one, one_mul, Nat.div_one]
    have hfil : D.filter (fun r => 1 ∣ r) = D := by
      ext r; simp
    rw [hfil]
    have hsq1 : ∀ r ∈ D, (μ r : ℝ) * ((μ r : ℝ) / (G * (Nat.totient r : ℝ))) =
        (1 / G) * ((1 : ℝ) / (Nat.totient r : ℝ)) := by
      intro r hr
      have hsq : Squarefree r := (Finset.mem_filter.mp hr).2
      have hm2 : (μ r : ℝ) ^ 2 = 1 := by
        have := ArithmeticFunction.moebius_sq (n := r)
        simp only [hsq, ↓reduceIte] at this
        exact_mod_cast this
      have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (hD_pos r hr)).ne'
      field_simp [hG_pos.ne', htot_ne]
      nlinarith [hm2]
    rw [Finset.sum_congr rfl hsq1, ← Finset.mul_sum]
    change (1 / G) * G = 1
    field_simp [hG_pos.ne']
  have hlam_bd : ∀ d ∈ D, |lam d| ≤ (z : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := hD_pos d hd
    have hd_le : (d : ℝ) ≤ z := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hsum_abs : |∑ r ∈ D.filter (fun r => d ∣ r), (μ (r / d) : ℝ) * Y r| ≤
        1 / (Nat.totient d : ℝ) := by
      calc |∑ r ∈ D.filter (fun r => d ∣ r), (μ (r / d) : ℝ) * Y r|
          ≤ ∑ r ∈ D.filter (fun r => d ∣ r), |(μ (r / d) : ℝ) * Y r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ D.filter (fun r => d ∣ r), (1 / G) * ((1 : ℝ) / (Nat.totient r : ℝ)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrD : r ∈ D := (Finset.mem_filter.mp hr).1
            have htot_pos : (0 : ℝ) < Nat.totient r := by
              exact_mod_cast Nat.totient_pos.mpr (hD_pos r hrD)
            have hm1 : |(μ (r / d) : ℝ)| ≤ 1 := by
              rcases ArithmeticFunction.moebius_eq_or (r / d) with h | h | h <;> (rw [h]; norm_num)
            have hm2 : |(μ r : ℝ)| ≤ 1 := by
              rcases ArithmeticFunction.moebius_eq_or r with h | h | h <;> (rw [h]; norm_num)
            simp only [Y, abs_mul, abs_div, abs_of_pos hG_pos, abs_of_pos htot_pos]
            have h1 : |(μ (r / d) : ℝ)| * (|(μ r : ℝ)| / (G * (Nat.totient r : ℝ))) ≤
                1 * (1 / (G * (Nat.totient r : ℝ))) :=
              mul_le_mul hm1 (div_le_div_of_nonneg_right hm2 (by positivity)) (by positivity) zero_le_one
            linarith [show 1 * (1 / (G * (Nat.totient r : ℝ))) = (1 / G) * (1 / (Nat.totient r : ℝ)) by ring]
        _ ≤ (1 / G) * (G / (Nat.totient d : ℝ)) := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdiv_le : ∑ r ∈ D.filter (fun r => d ∣ r), (1 : ℝ) / (Nat.totient r : ℝ) ≤
                ((1 : ℝ) / (Nat.totient d : ℝ)) * ∑ t ∈ D, (1 : ℝ) / (Nat.totient t : ℝ) := by
              let f : ℕ → ℕ := fun r => r / d
              have hsub : (D.filter (fun r => d ∣ r)).image f ⊆ D := by
                intro t ht
                obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
                have hrD := (Finset.mem_filter.mp hr).1
                have hdr := (Finset.mem_filter.mp hr).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨
                  Nat.div_pos (Nat.le_of_dvd (hD_pos r hrD) hdr) hd_pos,
                  (Nat.div_le_self r d).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hrD).1).2⟩,
                  Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hdr) (Finset.mem_filter.mp hrD).2⟩
              have hinj : Set.InjOn f ((D.filter (fun r => d ∣ r)) : Set ℕ) := by
                intro r₁ hr₁ r₂ hr₂ heq
                dsimp only [f] at heq
                rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2,
                  ← Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2, heq]
              have hterm : ∀ r ∈ D.filter (fun r => d ∣ r),
                  (1 : ℝ) / (Nat.totient r : ℝ) =
                  ((1 : ℝ) / (Nat.totient d : ℝ)) * ((1 : ℝ) / (Nat.totient (f r) : ℝ)) := by
                intro r hr
                have hrD := (Finset.mem_filter.mp hr).1
                have hdr := (Finset.mem_filter.mp hr).2
                have hmul : r = d * (r / d) := (Nat.mul_div_cancel' hdr).symm
                have hcop : d.Coprime (r / d) := by
                  have hsq_mul : Squarefree (d * (r / d)) := hmul ▸ (Finset.mem_filter.mp hrD).2
                  exact (Nat.squarefree_mul_iff.mp hsq_mul).1
                conv_lhs => rw [hmul]
                rw [Nat.totient_mul hcop, Nat.cast_mul, one_div_mul_one_div]
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
                ← Finset.sum_image (f := fun t : ℕ => (1 : ℝ) / (Nat.totient t : ℝ))
                  (fun a ha b hb h => hinj ha hb h)]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
                (by positivity)
            simpa [G, div_eq_mul_inv, mul_comm] using hdiv_le
        _ = 1 / (Nat.totient d : ℝ) := by field_simp [hG_pos.ne']
    have htot_ge1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    have hd_r_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    simp only [lam, abs_mul, abs_of_nonneg hd_r_nn]
    calc (d : ℝ) * |∑ r ∈ D.filter (fun r => d ∣ r), (μ (r / d) : ℝ) * Y r|
        ≤ (d : ℝ) * (1 / (Nat.totient d : ℝ)) := mul_le_mul_of_nonneg_left hsum_abs hd_r_nn
      _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ htot_ge1 (by linarith)) hd_r_nn
      _ ≤ (z : ℝ) := by linarith
  have hquad : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) = 1 / G := by
    have hlcm : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
        (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) *
          (∑ r ∈ D, if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) else 0) := by
      intro d₁ hd₁ d₂ hd₂
      have hd1_pos : (0 : ℝ) < d₁ := by exact_mod_cast hD_pos d₁ hd₁
      have hd2_pos : (0 : ℝ) < d₂ := by exact_mod_cast hD_pos d₂ hd₂
      have hlcm_pos : (0 : ℝ) < Nat.lcm d₁ d₂ := by
        exact_mod_cast Nat.lcm_pos (hD_pos d₁ hd₁) (hD_pos d₂ hd₂)
      have hgcd_lcm : ((Nat.gcd d₁ d₂ : ℕ) : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have hsum_gcd : ∑ r ∈ D, (if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) else 0) =
          ((Nat.gcd d₁ d₂ : ℕ) : ℝ) := by
        rw [← Finset.sum_filter]
        have hfeq : D.filter (fun r => r ∣ d₁ ∧ r ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
          ext r
          simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, D, Finset.mem_Icc]
          constructor
          · rintro ⟨_, h1, h2⟩
            exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left d₂ (hD_pos d₁ hd₁)).ne'⟩
          · rintro ⟨⟨h1, h2⟩, _⟩
            have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos h1 (hD_pos d₁ hd₁)
            have hr_le : r ≤ z := (Nat.le_of_dvd (hD_pos d₁ hd₁) h1).trans
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
            have hr_sq : Squarefree r := Squarefree.squarefree_of_dvd h1 (Finset.mem_filter.mp hd₁).2
            exact ⟨⟨⟨hr_pos, hr_le⟩, hr_sq⟩, h1, h2⟩
        rw [hfeq]
        exact_mod_cast Nat.sum_totient (Nat.gcd d₁ d₂)
      rw [hsum_gcd]
      have hfrac : ((Nat.gcd d₁ d₂ : ℕ) : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) = 1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
        rw [div_eq_div_iff (mul_pos hd1_pos hd2_pos).ne' hlcm_pos.ne', one_mul, hgcd_lcm]
      calc lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)
          = (lam d₁ * lam d₂) * (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by ring
        _ = (lam d₁ * lam d₂) * (((Nat.gcd d₁ d₂ : ℕ) : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) := by rw [hfrac]
        _ = (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) * ((Nat.gcd d₁ d₂ : ℕ) : ℝ) := by ring
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)
        = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ r ∈ D,
            if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
          rw [hlcm d₁ hd₁ d₂ hd₂, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      _ = ∑ r ∈ D, (Nat.totient r : ℝ) *
            (∑ d ∈ D.filter (fun d => r ∣ d), lam d / (d : ℝ)) ^ 2 := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext d₂
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          by_cases h2 : r ∣ d₂
          · simp only [h2, and_true, ↓reduceIte, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            by_cases h1 : r ∣ d₁ <;> simp [h1, mul_left_comm, mul_comm]
          · simp [h2]
      _ = ∑ r ∈ D, (Nat.totient r : ℝ) * (Y r) ^ 2 :=
          Finset.sum_congr rfl fun r hr => by rw [hmob r hr]
      _ = 1 / G := by
          have hterm : ∀ r ∈ D, (Nat.totient r : ℝ) * (Y r) ^ 2 =
              (1 / G ^ 2) * ((1 : ℝ) / (Nat.totient r : ℝ)) := by
            intro r hr
            have hsq : Squarefree r := (Finset.mem_filter.mp hr).2
            have hm2 : (μ r : ℝ) ^ 2 = 1 := by
              have := ArithmeticFunction.moebius_sq (n := r)
              simp only [hsq, ↓reduceIte] at this; exact_mod_cast this
            have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.totient_pos.mpr (hD_pos r hr)).ne'
            simp only [Y]
            field_simp [hG_pos.ne', htot_ne]
            nlinarith [hm2]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          change (1 / G ^ 2) * G = 1 / G
          field_simp [hG_pos.ne']
  have hsieve : (GranvilleLumley.CRTInterchange.coprimeCount N x y : ℝ) ≤
      ∑ n ∈ Finset.Icc x (x + (y : ℤ)), (∑ d ∈ D, if (d : ℤ) ∣ n then lam d else 0) ^ 2 := by
    rw [GranvilleLumley.CRTInterchange.coprimeCount_def]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hcop : Int.gcd n N = 1
    · simp only [hcop, ↓reduceIte, Nat.cast_one]
      have honly1 : ∑ d ∈ D, (if (d : ℤ) ∣ n then lam d else 0) = lam 1 := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro d hd hd1
          have hndvd : ¬ ((d : ℤ) ∣ n) := by
            intro hdn
            have hd_nat : d ∣ n.natAbs := Int.natCast_dvd.mp hdn
            have hdg : d ∣ Int.gcd n N := Nat.dvd_gcd hd_nat (hD_dvd_N d hd)
            rw [hcop] at hdg
            exact hd1 (Nat.dvd_one.mp hdg)
          simp [hndvd]
        · intro h; exact absurd h1D h
      rw [honly1, hlam1, one_pow]
    · simp only [hcop, ↓reduceIte, Nat.cast_zero]
      exact sq_nonneg _
  have hexpand : ∑ n ∈ Finset.Icc x (x + (y : ℤ)),
      (∑ d ∈ D, if (d : ℤ) ∣ n then lam d else 0) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.Icc x (x + (y : ℤ))).filter (fun n => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n)).card : ℝ) := by
    calc ∑ n ∈ Finset.Icc x (x + (y : ℤ)), (∑ d ∈ D, if (d : ℤ) ∣ n then lam d else 0) ^ 2
        = ∑ n ∈ Finset.Icc x (x + (y : ℤ)), ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then lam d₁ * lam d₂ else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          have hiff : ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n ↔ (d₁ : ℤ) ∣ n ∧ (d₂ : ℤ) ∣ n := by
            rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
          by_cases h1 : (d₁ : ℤ) ∣ n <;> by_cases h2 : (d₂ : ℤ) ∣ n <;> simp [hiff, h1, h2]
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ n ∈ Finset.Icc x (x + (y : ℤ)),
            if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then lam d₁ * lam d₂ else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
            (((Finset.Icc x (x + (y : ℤ))).filter (fun n => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n)).card : ℝ) := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hrem_sum : ∑ d₁ ∈ D, ∑ d₂ ∈ D, |lam d₁| * |lam d₂| ≤ (z : ℝ) ^ 4 := by
    have hD_card : (D.card : ℝ) ≤ (z : ℝ) := by
      have hc : D.card ≤ (Finset.Icc 1 z).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hc
      exact_mod_cast (by omega : D.card ≤ z)
    have h1 : ∑ d ∈ D, |lam d| ≤ (z : ℝ) ^ 2 := by
      calc ∑ d ∈ D, |lam d| ≤ ∑ _d ∈ D, (z : ℝ) := Finset.sum_le_sum hlam_bd
        _ = (D.card : ℝ) * (z : ℝ) := by simp
        _ ≤ (z : ℝ) * (z : ℝ) := mul_le_mul_of_nonneg_right hD_card (Nat.cast_nonneg z)
        _ = (z : ℝ) ^ 2 := by ring
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, |lam d₁| * |lam d₂|
        = (∑ d ∈ D, |lam d|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
      _ ≤ ((z : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h1 2
      _ = (z : ℝ) ^ 4 := by ring
  have hfinal_expand :
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.Icc x (x + (y : ℤ))).filter (fun n => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n)).card : ℝ) ≤
      ((y + 1 : ℕ) : ℝ) / G + (z : ℝ) ^ 4 := by
    have hterm_le : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        lam d₁ * lam d₂ *
          (((Finset.Icc x (x + (y : ℤ))).filter (fun n => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n)).card : ℝ) ≤
        ((y + 1 : ℕ) : ℝ) * (lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) + |lam d₁| * |lam d₂| := by
      intro d₁ hd₁ d₂ hd₂
      have herr := card_multiples_Icc_sub_le x y (Nat.lcm d₁ d₂)
        (Nat.lcm_pos (hD_pos d₁ hd₁) (hD_pos d₂ hd₂))
      have habs : |lam d₁ * lam d₂ *
          ((((Finset.Icc x (x + (y : ℤ))).filter (fun n => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n)).card : ℝ) -
            ((y + 1 : ℕ) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))| ≤ |lam d₁| * |lam d₂| := by
        rw [abs_mul, abs_mul]
        calc |lam d₁| * |lam d₂| *
              |(((Finset.Icc x (x + (y : ℤ))).filter (fun n => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n)).card : ℝ) -
                ((y + 1 : ℕ) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)|
            ≤ |lam d₁| * |lam d₂| * 1 := mul_le_mul_of_nonneg_left herr (by positivity)
          _ = |lam d₁| * |lam d₂| := mul_one _
      have hle := (abs_le.mp habs).2
      have hlin : lam d₁ * lam d₂ * (((y + 1 : ℕ) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
          ((y + 1 : ℕ) : ℝ) * (lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by ring
      linarith
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
            (((Finset.Icc x (x + (y : ℤ))).filter (fun n => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n)).card : ℝ)
        ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            (((y + 1 : ℕ) : ℝ) * (lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) + |lam d₁| * |lam d₂|) :=
          Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hterm_le d₁ hd₁ d₂ hd₂
      _ = ((y + 1 : ℕ) : ℝ) * (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) +
            (∑ d₁ ∈ D, ∑ d₂ ∈ D, |lam d₁| * |lam d₂|) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ((y + 1 : ℕ) : ℝ) / G + ∑ d₁ ∈ D, ∑ d₂ ∈ D, |lam d₁| * |lam d₂| := by
          rw [hquad]; ring
      _ ≤ ((y + 1 : ℕ) : ℝ) / G + (z : ℝ) ^ 4 := by linarith
  have hG_div : ((y + 1 : ℕ) : ℝ) / G ≤ ((y + 1 : ℕ) : ℝ) / Real.log ((z + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hlogz_pos hG_ge
  linarith [hsieve.trans (hexpand ▸ hfinal_expand)]

lemma primorial_div_totient_le :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 2 ≤ p →
      ((GranvilleLumley.CRTInterchange.primorial p : ℕ) : ℝ) /
        (Nat.totient (GranvilleLumley.CRTInterchange.primorial p) : ℝ) ≤ C * Real.log (p : ℝ) := by
  obtain ⟨K, hK_nn, hK⟩ := GranvilleLumley.MertensBand.bandRecipSum_bound
  let C₀ : ℝ := Real.exp (Real.log 2 + K / Real.log 2 + 2) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₀, by positivity, fun p hp => ?_⟩
  have hple : (Finset.range (p + 1)).filter Nat.Prime = p.primesLE :=
    (Nat.primesLE_eq_filter_range p).symm
  have hprimes : ∀ q ∈ p.primesLE, q.Prime := fun q hq => (Nat.mem_primesLE.mp hq).2
  have hdiv_eq : ((GranvilleLumley.CRTInterchange.primorial p : ℕ) : ℝ) /
      (Nat.totient (GranvilleLumley.CRTInterchange.primorial p) : ℝ) =
      ∏ q ∈ p.primesLE, (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
    rw [GranvilleLumley.CRTInterchange.primorial_def, hple]
    exact GranvilleLumley.CRTInterchange.div_totient_eq_prod_primes p.primesLE hprimes
  rw [hdiv_eq]
  have hprod_pos : 0 < ∏ q ∈ p.primesLE, (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
    refine Finset.prod_pos fun q hq => ?_
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hprimes q hq).two_le
    exact inv_pos.mpr (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
  have hlog_prod : Real.log (∏ q ∈ p.primesLE, (1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤
      Real.log (Real.log (p : ℝ)) + (Real.log 2 + K / Real.log 2 + 2) - Real.log (Real.log 2) := by
    rw [Real.log_prod fun q hq => by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hprimes q hq).two_le
      exact (inv_pos.mpr (by rw [sub_pos, div_lt_one (by linarith)]; linarith)).ne']
    have h2mem : 2 ∈ p.primesLE := Nat.mem_primesLE.mpr ⟨hp, Nat.prime_two⟩
    have herase : p.primesLE.erase 2 = p.primesLE.filter (fun q => 2 < q) := by
      ext q; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨hne, hle, hqp⟩
        have := hqp.two_le
        exact ⟨⟨hle, hqp⟩, by omega⟩
      · rintro ⟨⟨hle, hqp⟩, hgt⟩
        exact ⟨by omega, hle, hqp⟩
    rw [← Finset.add_sum_erase _ _ h2mem, herase]
    have hterm2 : Real.log ((1 - (1 : ℝ) / ((2 : ℕ) : ℝ))⁻¹) = Real.log 2 := by norm_num
    rw [hterm2]
    have htail : ∑ q ∈ p.primesLE.filter (fun q => 2 < q), Real.log ((1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤
        GranvilleLumley.MertensBand.bandRecipSum 2 p + 2 := by
      have hsub : p.primesLE.filter (fun q => 2 < q) ⊆ Finset.Ico 3 (p + 1) := fun q hq => by
        have hm := Finset.mem_filter.mp hq
        exact Finset.mem_Ico.mpr ⟨by omega, by have := (Nat.mem_primesLE.mp hm.1).1; omega⟩
      have hstep : ∀ q ∈ p.primesLE.filter (fun q => 2 < q),
          Real.log ((1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤ 1 / (q : ℝ) + 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
        intro q hq
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2.two_le
        have hpos1 : 0 < 1 - (1 : ℝ) / (q : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
        have halg : (1 - (1 : ℝ) / (q : ℝ))⁻¹ - 1 = 1 / (q : ℝ) + 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
          field_simp [(by linarith : (q : ℝ) ≠ 0), (by linarith : (q : ℝ) - 1 ≠ 0)]; ring
        linarith
      have htel : ∀ m : ℕ, 2 ≤ m →
          ∑ n ∈ Finset.Ico 3 (m + 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
            1 / 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top (by omega : 3 ≤ m + 1), ih]
          push_cast; ring
      calc ∑ q ∈ p.primesLE.filter (fun q => 2 < q), Real.log ((1 - (1 : ℝ) / (q : ℝ))⁻¹)
          ≤ ∑ q ∈ p.primesLE.filter (fun q => 2 < q), (1 / (q : ℝ) + 1 / ((q : ℝ) * ((q : ℝ) - 1))) :=
            Finset.sum_le_sum hstep
        _ = GranvilleLumley.MertensBand.bandRecipSum 2 p +
              ∑ q ∈ p.primesLE.filter (fun q => 2 < q), 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
            rw [Finset.sum_add_distrib, ← GranvilleLumley.MertensBand.bandRecipSum_def]
        _ ≤ GranvilleLumley.MertensBand.bandRecipSum 2 p +
              ∑ n ∈ Finset.Ico 3 (p + 1), 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
            add_le_add le_rfl
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
                have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by have := (Finset.mem_Ico.mp hn).1; omega : 2 ≤ n)
                exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith)))
        _ = GranvilleLumley.MertensBand.bandRecipSum 2 p +
              ∑ n ∈ Finset.Ico 3 (p + 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
            congr 1; refine Finset.sum_congr rfl fun n hn => ?_
            have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by have := (Finset.mem_Ico.mp hn).1; omega : 2 ≤ n)
            field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0)]; ring
        _ = GranvilleLumley.MertensBand.bandRecipSum 2 p + (1 / 2 - 1 / (p : ℝ)) := by rw [htel p hp]
        _ ≤ GranvilleLumley.MertensBand.bandRecipSum 2 p + 2 := by
            have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
            linarith
    have hband := (abs_le.mp (hK le_rfl hp)).2
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    rw [Real.log_div hlogp_pos.ne' (by simpa using hlog2_pos.ne')] at hband
    norm_num at hband
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_prod
  rw [Real.exp_log hprod_pos] at hexp
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hrhs_eq : Real.exp (Real.log (Real.log (p : ℝ)) + (Real.log 2 + K / Real.log 2 + 2) - Real.log (Real.log 2)) =
      C₀ * Real.log (p : ℝ) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hlogp_pos, Real.exp_log hlog2_pos]
    simp only [C₀]; ring
  linarith

theorem normalisedMax_isBoundedUnder :
    Filter.IsBoundedUnder (· ≤ ·) (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime})
      (fun p => (GranvilleLumley.CRTInterchange.maxCoprimeCount
          (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2) : ℝ) /
        GranvilleLumley.CRTInterchange.meanCoprimeCount
          (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := primorial_div_totient_le
  refine ⟨4 * C, ?_⟩
  rw [Filter.eventually_map]
  have hp_rpow : Tendsto (fun p : ℕ => (p : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun p => by positivity) (fun p => ?_)
      (show Tendsto (fun p : ℕ => 3 / (p : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop hp_rpow)
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
      have hlog_le : Real.log (p : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 3 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp_pos (1 / 3 : ℝ))
        rw [Real.log_rpow hp_pos] at h; linarith
      have hmul_pow : (p : ℝ) ^ (1 / 3 : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ) = (p : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hp_pos _)]
      nlinarith [Real.rpow_pos_of_pos hp_pos (1 / 3 : ℝ)]
  have hev_atTop : ∀ᶠ p : ℕ in atTop,
      (GranvilleLumley.CRTInterchange.maxCoprimeCount
          (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2) : ℝ) /
        GranvilleLumley.CRTInterchange.meanCoprimeCount
          (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2) ≤ 4 * C := by
    filter_upwards [hp_rpow.eventually_ge_atTop 2, eventually_ge_atTop 8,
      hlog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with p hp13 hp8 hld
    let z : ℕ := ⌊(p : ℝ) ^ (1 / 3 : ℝ)⌋₊
    have hz2 : 2 ≤ z := (Nat.le_floor_iff (by positivity)).mpr hp13
    have hz_le_r : (z : ℝ) ≤ (p : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hzp : z ≤ p := by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
      have hle : (p : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      rw [Real.rpow_one] at hle
      exact_mod_cast hz_le_r.trans hle
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlogz : Real.log (p : ℝ) / 3 ≤ Real.log ((z + 1 : ℕ) : ℝ) := by
      have hgt : (p : ℝ) ^ (1 / 3 : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_floor_add_one ((p : ℝ) ^ (1 / 3 : ℝ))).le
      have h := Real.log_le_log (Real.rpow_pos_of_pos hp_pos _) hgt
      rw [Real.log_rpow hp_pos] at h; linarith
    have hz4_le : (z : ℝ) ^ 4 ≤ ((p ^ 2 + 1 : ℕ) : ℝ) / Real.log (p : ℝ) := by
      have hz4_p : (z : ℝ) ^ 4 ≤ (p : ℝ) ^ (4 / 3 : ℝ) := by
        calc (z : ℝ) ^ 4 ≤ ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_r 4
          _ = (p : ℝ) ^ ((1 / 3 : ℝ) * 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
          _ = (p : ℝ) ^ (4 / 3 : ℝ) := by norm_num
      have hmul_p : (p : ℝ) ^ (4 / 3 : ℝ) * (p : ℝ) ^ (2 / 3 : ℝ) = (p : ℝ) ^ 2 := by
        rw [← Real.rpow_add hp_pos]; norm_num
      have hlp_le : Real.log (p : ℝ) ≤ (p : ℝ) ^ (2 / 3 : ℝ) :=
        (div_lt_iff₀ (Real.rpow_pos_of_pos hp_pos _)).mp hld |>.le.trans_eq (one_mul _)
      rw [le_div_iff₀ hlogp_pos]
      have hp2_le : (p : ℝ) ^ 2 ≤ ((p ^ 2 + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc (z : ℝ) ^ 4 * Real.log (p : ℝ)
          ≤ (p : ℝ) ^ (4 / 3 : ℝ) * (p : ℝ) ^ (2 / 3 : ℝ) :=
            mul_le_mul hz4_p hlp_le hlogp_pos.le (by positivity)
        _ = (p : ℝ) ^ 2 := hmul_p
        _ ≤ ((p ^ 2 + 1 : ℕ) : ℝ) := hp2_le
    have hmax_le : (GranvilleLumley.CRTInterchange.maxCoprimeCount
        (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2) : ℝ) ≤
        4 * ((p ^ 2 + 1 : ℕ) : ℝ) / Real.log (p : ℝ) := by
      have hnat_bound : ∀ x : ℤ,
          (GranvilleLumley.CRTInterchange.coprimeCount
            (GranvilleLumley.CRTInterchange.primorial p) x (p ^ 2) : ℝ) ≤
          4 * ((p ^ 2 + 1 : ℕ) : ℝ) / Real.log (p : ℝ) := by
        intro x
        have hs := selberg_coprimeCount_le (y := p ^ 2) hz2 hzp x
        have h1 : ((p ^ 2 + 1 : ℕ) : ℝ) / Real.log ((z + 1 : ℕ) : ℝ) ≤
            3 * ((p ^ 2 + 1 : ℕ) : ℝ) / Real.log (p : ℝ) := by
          have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ ((p ^ 2 + 1 : ℕ) : ℝ))
            (by positivity : 0 < Real.log (p : ℝ) / 3) hlogz
          linarith [show ((p ^ 2 + 1 : ℕ) : ℝ) / (Real.log (p : ℝ) / 3) =
            3 * ((p ^ 2 + 1 : ℕ) : ℝ) / Real.log (p : ℝ) by ring]
        linarith only [hs, h1, hz4_le,
          show 3 * ((p ^ 2 + 1 : ℕ) : ℝ) / Real.log (p : ℝ) + ((p ^ 2 + 1 : ℕ) : ℝ) / Real.log (p : ℝ) =
            4 * ((p ^ 2 + 1 : ℕ) : ℝ) / Real.log (p : ℝ) by ring]
      have hmem_sSup : GranvilleLumley.CRTInterchange.maxCoprimeCount
          (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2) ∈
          {c : ℕ | ∃ x : ℤ, c = GranvilleLumley.CRTInterchange.coprimeCount
            (GranvilleLumley.CRTInterchange.primorial p) x (p ^ 2)} := by
        rw [GranvilleLumley.CRTInterchange.maxCoprimeCount_def]
        refine Nat.sSup_mem ⟨_, ⟨0, rfl⟩⟩ ⟨p ^ 2 + 1, ?_⟩
        rintro c ⟨x, rfl⟩
        rw [GranvilleLumley.CRTInterchange.coprimeCount_def]
        calc ((Finset.Icc x (x + ((p ^ 2 : ℕ) : ℤ))).filter
                (fun n => Int.gcd n (GranvilleLumley.CRTInterchange.primorial p) = 1)).card
            ≤ (Finset.Icc x (x + ((p ^ 2 : ℕ) : ℤ))).card := Finset.card_filter_le _ _
          _ = p ^ 2 + 1 := by rw [Int.card_Icc]; omega
      obtain ⟨x₀, hx₀⟩ := hmem_sSup
      rw [hx₀]
      exact hnat_bound x₀
    have hN_pos : 0 < GranvilleLumley.CRTInterchange.primorial p := by
      rw [GranvilleLumley.CRTInterchange.primorial_def]
      exact Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
    have hmean_pos : 0 < GranvilleLumley.CRTInterchange.meanCoprimeCount
        (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2) := by
      rw [GranvilleLumley.CRTInterchange.meanCoprimeCount_def]
      have hN_r : (0 : ℝ) < GranvilleLumley.CRTInterchange.primorial p := by exact_mod_cast hN_pos
      have htot_r : (0 : ℝ) < Nat.totient (GranvilleLumley.CRTInterchange.primorial p) := by
        exact_mod_cast Nat.totient_pos.mpr hN_pos
      positivity
    have hprim_div := hC p (by omega)
    rw [div_le_iff₀ hmean_pos]
    rw [GranvilleLumley.CRTInterchange.meanCoprimeCount_def]
    have hN_r : (0 : ℝ) < GranvilleLumley.CRTInterchange.primorial p := by exact_mod_cast hN_pos
    have htot_r : (0 : ℝ) < Nat.totient (GranvilleLumley.CRTInterchange.primorial p) := by
      exact_mod_cast Nat.totient_pos.mpr hN_pos
    have hp21_pos : (0 : ℝ) < ((p ^ 2 + 1 : ℕ) : ℝ) := by positivity
    have hstep : 4 * ((p ^ 2 + 1 : ℕ) : ℝ) / Real.log (p : ℝ) ≤
        4 * C * (((p ^ 2 + 1 : ℕ) : ℝ) * (Nat.totient (GranvilleLumley.CRTInterchange.primorial p) : ℝ) /
          (GranvilleLumley.CRTInterchange.primorial p : ℝ)) := by
      rw [div_le_iff₀ hlogp_pos]
      have h1 := mul_le_mul_of_nonneg_left hprim_div (by positivity : (0 : ℝ) ≤ 4 * ((p ^ 2 + 1 : ℕ) : ℝ) * (Nat.totient (GranvilleLumley.CRTInterchange.primorial p) : ℝ) / (GranvilleLumley.CRTInterchange.primorial p : ℝ))
      have hlhs : 4 * ((p ^ 2 + 1 : ℕ) : ℝ) * (Nat.totient (GranvilleLumley.CRTInterchange.primorial p) : ℝ) /
            (GranvilleLumley.CRTInterchange.primorial p : ℝ) *
            ((GranvilleLumley.CRTInterchange.primorial p : ℝ) /
              (Nat.totient (GranvilleLumley.CRTInterchange.primorial p) : ℝ)) =
          4 * ((p ^ 2 + 1 : ℕ) : ℝ) := by
        field_simp [hN_r.ne', htot_r.ne']
      have hrhs : 4 * ((p ^ 2 + 1 : ℕ) : ℝ) * (Nat.totient (GranvilleLumley.CRTInterchange.primorial p) : ℝ) /
            (GranvilleLumley.CRTInterchange.primorial p : ℝ) * (C * Real.log (p : ℝ)) =
          4 * C * (((p ^ 2 + 1 : ℕ) : ℝ) * (Nat.totient (GranvilleLumley.CRTInterchange.primorial p) : ℝ) /
            (GranvilleLumley.CRTInterchange.primorial p : ℝ)) * Real.log (p : ℝ) := by ring
      linarith
    exact hmax_le.trans hstep
  exact hev_atTop.filter_mono inf_le_left

end GranvilleLumley.SelbergUpperBound
