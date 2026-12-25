module

public import GranvilleLumley.FiniteCRT
public import GranvilleLumley.PrimeSums
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Primorial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

open Finset Filter Real Topology
open scoped Classical

namespace GranvilleLumley

@[expose] noncomputable def psiSmooth (x z : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → (q : ℝ) ≤ z)).card

@[expose] noncomputable def phiRough (x z : ℝ) : ℕ :=
  ((Finset.Icc 2 ⌊x⌋₊).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → z < (q : ℝ))).card

@[expose] def bandProd (a b : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Ioc a b).filter Nat.Prime, q

lemma bandProd_pos (a b : ℕ) : 0 < bandProd a b :=
  Finset.prod_pos fun _ hq => (Finset.mem_filter.mp hq).2.pos

lemma prime_dvd_bandProd_iff {a b q : ℕ} (hq : q.Prime) :
    q ∣ bandProd a b ↔ a < q ∧ q ≤ b := by
  unfold bandProd
  rw [hq.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨r, hr, hqr⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hr
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr.2).mp hqr
    subst heq
    exact hr.1
  · intro h
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr h, hq⟩, dvd_rfl⟩

lemma coprime_bandProd_iff {a b n : ℕ} :
    Nat.Coprime n (bandProd a b) ↔ ∀ q : ℕ, q.Prime → q ∣ n → ¬ (a < q ∧ q ≤ b) := by
  constructor
  · intro hcop q hq hqn hrange
    have hqb : q ∣ bandProd a b := (prime_dvd_bandProd_iff hq).mpr hrange
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqn hqb)
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set q := (Nat.gcd n (bandProd a b)).minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hq_gcd : q ∣ Nat.gcd n (bandProd a b) := Nat.minFac_dvd _
    exact h q hq (hq_gcd.trans (Nat.gcd_dvd_left _ _))
      ((prime_dvd_bandProd_iff hq).mp (hq_gcd.trans (Nat.gcd_dvd_right _ _)))

lemma bandProd_coprime_of_le {a b c d : ℕ} (hbc : b ≤ c) :
    Nat.Coprime (bandProd a b) (bandProd c d) := by
  rw [coprime_bandProd_iff]
  intro q hq hq1 h2
  have h1 := (prime_dvd_bandProd_iff hq).mp hq1
  omega

lemma primorial_coprime_bandProd {a b : ℕ} :
    Nat.Coprime (primorial a) (bandProd a b) := by
  rw [coprime_bandProd_iff]
  intro q hq hq1 h2
  have h1 := hq.dvd_primorial_iff.mp hq1
  omega

lemma primorial_mul_bandProd {a b : ℕ} (hab : a ≤ b) :
    primorial a * bandProd a b = primorial b := by
  unfold primorial bandProd
  have hdisj : Disjoint ((Finset.range (a + 1)).filter Nat.Prime)
      ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at h1 h2
    omega
  rw [← Finset.prod_union hdisj]
  congr 1
  ext q
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro (⟨h1, hq⟩ | ⟨⟨_, h2⟩, hq⟩)
    · exact ⟨by omega, hq⟩
    · exact ⟨by omega, hq⟩
  · rintro ⟨h, hq⟩
    by_cases hqa : q ≤ a
    · exact Or.inl ⟨by omega, hq⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, hq⟩

lemma totient_bandProd_div (a b : ℕ) :
    (Nat.totient (bandProd a b) : ℝ) / (bandProd a b : ℝ) =
      ∏ q ∈ (Finset.Ioc a b).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)) := by
  have hpf : (bandProd a b).primeFactors = (Finset.Ioc a b).filter Nat.Prime := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hq, hd, _⟩
      exact ⟨(prime_dvd_bandProd_iff hq).mp hd, hq⟩
    · rintro ⟨hr, hq⟩
      exact ⟨hq, (prime_dvd_bandProd_iff hq).mpr hr, (bandProd_pos a b).ne'⟩
  have htot := Nat.totient_mul_prod_primeFactors (bandProd a b)
  rw [hpf] at htot
  have hprod_eq : ∏ q ∈ (Finset.Ioc a b).filter Nat.Prime, q = bandProd a b := rfl
  rw [hprod_eq] at htot
  have hpos : (0 : ℝ) < (bandProd a b : ℝ) := by exact_mod_cast bandProd_pos a b
  have htotR : (Nat.totient (bandProd a b) : ℝ) * (bandProd a b : ℝ) =
      (bandProd a b : ℝ) * ∏ q ∈ (Finset.Ioc a b).filter Nat.Prime, ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast htot
  have htot_eq : (Nat.totient (bandProd a b) : ℝ) =
      ∏ q ∈ (Finset.Ioc a b).filter Nat.Prime, ((q - 1 : ℕ) : ℝ) := by
    have := mul_right_cancel₀ hpos.ne' (by linarith :
      (Nat.totient (bandProd a b) : ℝ) * (bandProd a b : ℝ) =
        (∏ q ∈ (Finset.Ioc a b).filter Nat.Prime, ((q - 1 : ℕ) : ℝ)) * (bandProd a b : ℝ))
    exact this
  rw [htot_eq, show (bandProd a b : ℝ) = ∏ q ∈ (Finset.Ioc a b).filter Nat.Prime, (q : ℝ) by
    unfold bandProd; push_cast; rfl, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2.two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self hq_pos.ne']

lemma psiSmooth_mono_left {x₁ x₂ z : ℝ} (h : x₁ ≤ x₂) : psiSmooth x₁ z ≤ psiSmooth x₂ z := by
  unfold psiSmooth
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.Icc_subset_Icc_right (Nat.floor_mono h)

lemma psiSmooth_eq_floor_of_le {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) :
    psiSmooth x z = ⌊x⌋₊ := by
  unfold psiSmooth
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → (q : ℝ) ≤ z) =
      Finset.Icc 1 ⌊x⌋₊ := by
    rw [Finset.filter_eq_self]
    intro n hn q hq hqn
    simp only [Finset.mem_Icc] at hn
    have hqn_le : q ≤ n := Nat.le_of_dvd (by omega) hqn
    have h1 : (q : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hqn_le.trans hn.2
    exact h1.trans ((Nat.floor_le hx).trans hxz)
  rw [hfilt, Nat.card_Icc]
  omega

theorem psiSmooth_log_ineq {x z : ℝ} (hx : 1 ≤ x) (hz : 1 ≤ z) :
    ∑ q ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime,
        Real.log (q : ℝ) * (psiSmooth (x / (q : ℝ)) z : ℝ) ≤
      (psiSmooth x z : ℝ) * Real.log x := by
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → (q : ℝ) ≤ z)
  set P := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  have h1 : ∑ n ∈ S, Real.log (n : ℝ) ≤ (S.card : ℝ) * Real.log x := by
    calc ∑ n ∈ S, Real.log (n : ℝ)
        ≤ ∑ _n ∈ S, Real.log x := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le (by linarith))
          exact Real.log_le_log hn_pos hn_le
      _ = (S.card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ n ∈ S, ∑ q ∈ P, (if q ∣ n then Real.log (q : ℝ) else 0) ≤
      ∑ n ∈ S, Real.log (n : ℝ) := by
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn_ne : n ≠ 0 := by omega
    have hprod_dvd : (∏ q ∈ P.filter (fun q => q ∣ n), q) ∣ n := by
      refine Finset.prod_primes_dvd _ (fun q hq => ?_) (fun q hq => (Finset.mem_filter.mp hq).2)
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.prime
    have hprod_le : (∏ q ∈ P.filter (fun q => q ∣ n), q : ℕ) ≤ n :=
      Nat.le_of_dvd (by omega) hprod_dvd
    have hprod_pos_nat : 0 < ∏ q ∈ P.filter (fun q => q ∣ n), q :=
      Finset.prod_pos fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.pos
    have hprod_pos : (0 : ℝ) < ((∏ q ∈ P.filter (fun q => q ∣ n), q : ℕ) : ℝ) := by
      exact_mod_cast hprod_pos_nat
    have hlog_le : Real.log ((∏ q ∈ P.filter (fun q => q ∣ n), q : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
    rw [← Finset.sum_filter]
    have hlog_prod : Real.log ((∏ q ∈ P.filter (fun q => q ∣ n), q : ℕ) : ℝ) =
        ∑ q ∈ P.filter (fun q => q ∣ n), Real.log (q : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro q hq
      have hqp := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      exact_mod_cast hqp.ne_zero
    linarith
  have h3 : ∑ n ∈ S, ∑ q ∈ P, (if q ∣ n then Real.log (q : ℝ) else 0) =
      ∑ q ∈ P, Real.log (q : ℝ) * (psiSmooth (x / (q : ℝ)) z : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hq
    have hq_pos : 0 < q := hq.2.pos
    have hq_le_z : (q : ℝ) ≤ z := (Nat.cast_le.mpr hq.1.2).trans (Nat.floor_le (by linarith))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    exact_mod_cast (show (S.filter (fun n => q ∣ n)).card = psiSmooth (x / (q : ℝ)) z by
      unfold psiSmooth
      refine Finset.card_bij (fun n _ => n / q) ?_ ?_ ?_
      · intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        have hmul : q * (n / q) = n := Nat.mul_div_cancel' hn.2
        have h1_le : 1 ≤ n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hq_pos
        have hle_fl : n / q ≤ ⌊x / (q : ℝ)⌋₊ := by
          rw [Nat.le_floor_iff (by positivity)]
          have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
          rw [le_div_iff₀ hqR]
          have hmulR : ((n / q : ℕ) : ℝ) * (q : ℝ) = (n : ℝ) := by
            exact_mod_cast (mul_comm (n / q) q ▸ hmul)
          rw [hmulR]
          exact (Nat.cast_le.mpr hn.1.1.2).trans (Nat.floor_le (by linarith))
        refine ⟨⟨h1_le, hle_fl⟩, fun r hr hrd => hn.1.2 r hr (hrd.trans (Nat.div_dvd_of_dvd hn.2))⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter] at hn₁ hn₂
        rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        refine ⟨q * m, ?_, Nat.mul_div_cancel_left m hq_pos⟩
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        have hle_x : q * m ≤ ⌊x⌋₊ := by
          rw [Nat.le_floor_iff (by linarith)]
          have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
          have hmR : (m : ℝ) ≤ x / (q : ℝ) :=
            (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le (by positivity))
          have h1 := (le_div_iff₀ hqR).mp hmR
          push_cast; linarith
        refine ⟨⟨⟨by nlinarith, hle_x⟩, fun r hr hrd => ?_⟩, dvd_mul_right q m⟩
        rcases hr.dvd_mul.mp hrd with hrq | hrm
        · have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq.2).mp hrq
          subst heq; exact hq_le_z
        · exact hm.2 r hr hrm)
  have hS : S.card = psiSmooth x z := rfl
  rw [hS] at h1
  linarith

theorem phiRough_ge_primes_add_sum {x z : ℝ} (hz : 1 ≤ z) (hzx : z ≤ x) :
    ((Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime).card +
      ∑ ℓ ∈ (Finset.Ioc ⌊z⌋₊ ⌊Real.sqrt x⌋₊).filter Nat.Prime,
        phiRough (x / (ℓ : ℝ)) ((ℓ : ℝ) - 1) ≤
      phiRough x z := by
  set R := (Finset.Icc 2 ⌊x⌋₊).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → z < (q : ℝ))
  set Rp := R.filter Nat.Prime
  set Rc := R.filter (fun n => ¬ n.Prime)
  have hsplit : R.card = Rp.card + Rc.card :=
    (Finset.card_filter_add_card_filter_not (s := R) (p := Nat.Prime)).symm
  have hprimes_sub : (Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime ⊆ Rp := by
    intro q hq
    simp only [Rp, R, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    have hqz : z < (q : ℝ) := (Nat.floor_lt (by linarith)).mp hq.1.1
    refine ⟨⟨⟨hq.2.two_le, hq.1.2⟩, fun r hr hrq => ?_⟩, hq.2⟩
    have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq.2).mp hrq
    subst heq; exact hqz
  have hRp_ge : ((Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime).card ≤ Rp.card :=
    Finset.card_le_card hprimes_sub
  set Lset := (Finset.Ioc ⌊z⌋₊ ⌊Real.sqrt x⌋₊).filter Nat.Prime
  have hRc_ge : ∑ ℓ ∈ Lset, phiRough (x / (ℓ : ℝ)) ((ℓ : ℝ) - 1) ≤ Rc.card := by
    let f : (ℓ : ℕ) → Finset ℕ := fun ℓ =>
      (Finset.Icc 2 ⌊x / (ℓ : ℝ)⌋₊).filter
        (fun m => ∀ q : ℕ, q.Prime → q ∣ m → ((ℓ : ℝ) - 1) < (q : ℝ))
    have hcard_sum : ∑ ℓ ∈ Lset, phiRough (x / (ℓ : ℝ)) ((ℓ : ℝ) - 1) =
        (Lset.sigma f).card := by
      rw [Finset.card_sigma]; rfl
    rw [hcard_sum]
    refine Finset.card_le_card_of_injOn (fun p => p.1 * p.2) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Lset, f, Finset.mem_filter, Finset.mem_Ioc,
        Finset.mem_Icc] at hp
      simp only [Finset.mem_coe, Rc, R, Finset.mem_filter, Finset.mem_Icc]
      have hℓ_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp.1.2.pos
      have hℓz : z < (p.1 : ℝ) := (Nat.floor_lt (by linarith)).mp hp.1.1.1
      have hx0 : 0 ≤ x := by linarith
      have hle_x : p.1 * p.2 ≤ ⌊x⌋₊ := by
        rw [Nat.le_floor_iff hx0]
        have hm : (p.2 : ℝ) ≤ x / (p.1 : ℝ) :=
          (Nat.cast_le.mpr hp.2.1.2).trans (Nat.floor_le (div_nonneg hx0 hℓ_pos.le))
        have hmul := (le_div_iff₀ hℓ_pos).mp hm
        push_cast; linarith
      have hge2 : 2 ≤ p.1 * p.2 := by nlinarith [hp.1.2.two_le, hp.2.1.1]
      have hrough : ∀ q : ℕ, q.Prime → q ∣ p.1 * p.2 → z < (q : ℝ) := by
        intro q hq hqd
        rcases hq.dvd_mul.mp hqd with hq1 | hq2
        · have heq : q = p.1 := (Nat.prime_dvd_prime_iff_eq hq hp.1.2).mp hq1
          subst heq; exact hℓz
        · have hqgt : (p.1 : ℝ) - 1 < (q : ℝ) := hp.2.2 q hq hq2
          have hqge : p.1 ≤ q := by
            have : (p.1 : ℝ) < (q : ℝ) + 1 := by linarith
            have : p.1 < q + 1 := by exact_mod_cast this
            omega
          exact hℓz.trans_le (by exact_mod_cast hqge)
      have hnotp : ¬ (p.1 * p.2).Prime :=
        Nat.not_prime_mul hp.1.2.one_lt.ne' (by omega)
      exact ⟨⟨⟨hge2, hle_x⟩, hrough⟩, hnotp⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Lset, f, Finset.mem_filter, Finset.mem_Ioc,
        Finset.mem_Icc] at hp₁ hp₂
      have hminFac : ∀ ℓ m : ℕ, ℓ.Prime → 2 ≤ m →
          (∀ q : ℕ, q.Prime → q ∣ m → ((ℓ : ℝ) - 1) < (q : ℝ)) →
          (ℓ * m).minFac = ℓ := by
        intro ℓ m hℓ hm hqm
        have hne1 : ℓ * m ≠ 1 := by nlinarith [hℓ.two_le]
        have hmf_p : (ℓ * m).minFac.Prime := Nat.minFac_prime hne1
        have hmf_le : (ℓ * m).minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓ.two_le (dvd_mul_right ℓ m)
        rcases hmf_p.dvd_mul.mp (Nat.minFac_dvd (ℓ * m)) with h1 | h2
        · exact (Nat.prime_dvd_prime_iff_eq hmf_p hℓ).mp h1
        · have hgt := hqm _ hmf_p h2
          have hge : ℓ ≤ (ℓ * m).minFac := by
            have : (ℓ : ℝ) < ((ℓ * m).minFac : ℝ) + 1 := by linarith
            have : ℓ < (ℓ * m).minFac + 1 := by exact_mod_cast this
            omega
          omega
      dsimp only at heq
      have hmf1 := hminFac p₁.1 p₁.2 hp₁.1.2 hp₁.2.1.1 hp₁.2.2
      have hmf2 := hminFac p₂.1 p₂.2 hp₂.1.2 hp₂.2.1.1 hp₂.2.2
      have hfst : p₁.1 = p₂.1 := by rw [← hmf1, ← hmf2, heq]
      have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp₁.1.2.pos (hfst ▸ heq)
      exact Sigma.ext hfst (heq_of_eq hsnd)
  change ((Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime).card +
      ∑ ℓ ∈ Lset, phiRough (x / (ℓ : ℝ)) ((ℓ : ℝ) - 1) ≤ R.card
  omega

theorem coprimeCountUpTo_ge_smooth_add_sum {x y z : ℝ} (hz : 1 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    psiSmooth x z +
      ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ)),
        psiSmooth (x / (n : ℝ)) z ≤
      coprimeCountUpTo (bandProd ⌊z⌋₊ ⌊y⌋₊) ⌊x⌋₊ := by
  set Rset := (Finset.Icc 2 ⌊x⌋₊).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ))
  set Nset := insert 1 Rset
  have h1_notmem : 1 ∉ Rset := by simp [Rset]
  let sm : ℕ → Finset ℕ := fun n =>
    (Finset.Icc 1 ⌊x / (n : ℝ)⌋₊).filter (fun m => ∀ q : ℕ, q.Prime → q ∣ m → (q : ℝ) ≤ z)
  have hlhs : psiSmooth x z + ∑ n ∈ Rset, psiSmooth (x / (n : ℝ)) z = (Nset.sigma sm).card := by
    rw [Finset.card_sigma, Finset.sum_insert h1_notmem]
    congr 1
    simp [sm, psiSmooth]
  rw [hlhs]
  unfold coprimeCountUpTo
  refine Finset.card_le_card_of_injOn (fun p => p.1 * p.2) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Nset, Rset, sm, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have hn_pos : 0 < p.1 := by
      rcases hp.1 with h1 | h2 <;> omega
    have hnR_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hn_pos
    have hx0 : 0 ≤ x := by linarith
    have hle_x : p.1 * p.2 ≤ ⌊x⌋₊ := by
      rw [Nat.le_floor_iff hx0]
      have hm : (p.2 : ℝ) ≤ x / (p.1 : ℝ) :=
        (Nat.cast_le.mpr hp.2.1.2).trans (Nat.floor_le (div_nonneg hx0 hnR_pos.le))
      have hmul := (le_div_iff₀ hnR_pos).mp hm
      push_cast; linarith
    refine ⟨⟨by nlinarith [hp.2.1.1], hle_x⟩, ?_⟩
    rw [coprime_bandProd_iff]
    intro q hq hqd ⟨hqlo, hqhi⟩
    have hqz : z < (q : ℝ) := (Nat.floor_lt (by linarith)).mp hqlo
    have hqy : (q : ℝ) ≤ y := (Nat.cast_le.mpr hqhi).trans (Nat.floor_le (by linarith))
    rcases hq.dvd_mul.mp hqd with hqn | hqm
    · rcases hp.1 with h1 | h2
      · rw [h1] at hqn; exact hq.not_dvd_one hqn
      · linarith [h2.2 q hq hqn]
    · linarith [hp.2.2 q hq hqm]
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Nset, Rset, sm, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
    have hcop : ∀ n m : ℕ,
        (n = 1 ∨ (2 ≤ n ∧ n ≤ ⌊x⌋₊) ∧ ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ)) →
        (∀ q : ℕ, q.Prime → q ∣ m → (q : ℝ) ≤ z) →
        Nat.Coprime n m := by
      intro n m hn hm
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set q := (Nat.gcd n m).minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hqn : q ∣ n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hqm : q ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      rcases hn with rfl | h2
      · exact hq.not_dvd_one hqn
      · linarith [h2.2 q hq hqn, hm q hq hqm]
    have hc12 : Nat.Coprime p₁.1 p₂.2 := hcop p₁.1 p₂.2 hp₁.1 hp₂.2.2
    have hc21 : Nat.Coprime p₂.1 p₁.2 := hcop p₂.1 p₁.2 hp₂.1 hp₁.2.2
    have hd1 : p₁.1 ∣ p₂.1 := hc12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p₁.1 p₁.2)
    have hd2 : p₂.1 ∣ p₁.1 := hc21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p₂.1 p₂.2)
    have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hn1_pos : 0 < p₁.1 := by rcases hp₁.1 with h1 | h2 <;> omega
    have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hn1_pos (hfst ▸ heq)
    exact Sigma.ext hfst (heq_of_eq hsnd)

theorem phiRough_div_eventually_small {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y → ∀ x : ℝ, y ≤ x → (phiRough x y : ℝ) / x ≤ ε := by
  set a : ℝ := min (ε / 4) (1 / 2)
  have ha_pos : 0 < a := lt_min (by positivity) (by norm_num)
  have ha_lt1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hlim := tendsto_prod_one_sub_inv_prime ha_pos ha_lt1
  have hdist := (Metric.tendsto_atTop.mp hlim) (ε / 4) (by positivity)
  obtain ⟨X₀, hX₀⟩ := hdist
  set X : ℝ := max X₀ 2
  have hX_ge2 : 2 ≤ X := le_max_right _ _
  have hprod_le : ∏ q ∈ (Finset.Ioc ⌊X ^ a⌋₊ ⌊X ^ (1 : ℝ)⌋₊).filter Nat.Prime,
      (1 - (1 : ℝ) / (q : ℝ)) ≤ ε / 2 := by
    have hd := hX₀ X (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hd
    have ha_le : a / 1 ≤ ε / 4 := by rw [div_one]; exact min_le_left _ _
    linarith
  set Q := bandProd ⌊X ^ a⌋₊ ⌊X ^ (1 : ℝ)⌋₊
  have hQ_pos : 0 < Q := bandProd_pos _ _
  have htot_div : (Nat.totient Q : ℝ) / (Q : ℝ) ≤ ε / 2 := by
    rw [totient_bandProd_div]
    exact hprod_le
  refine ⟨max (max X 2) (2 * (Q : ℝ) / ε + 1), (le_max_right X 2).trans (le_max_left _ _),
    fun y hy x hyx => ?_⟩
  have hy_X : X ≤ y := (le_max_left X 2).trans ((le_max_left _ _).trans hy)
  have hy_pos : 0 < y := by linarith
  have hx_pos : 0 < x := hy_pos.trans_le hyx
  have hsub :
      (Finset.Icc 2 ⌊x⌋₊).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → y < (q : ℝ)) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n Q) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨⟨by omega, hn.1.2⟩, ?_⟩
    rw [coprime_bandProd_iff]
    intro q hq hqn ⟨_, hqhi⟩
    have hqX : (q : ℝ) ≤ X := by
      have : (q : ℝ) ≤ (⌊X ^ (1 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hqhi
      have h1 : (⌊X ^ (1 : ℝ)⌋₊ : ℝ) ≤ X := (Nat.floor_le (by positivity)).trans_eq (Real.rpow_one X)
      exact this.trans h1
    linarith [hn.2 q hq hqn]
  have hcop_le : ∀ M : ℕ,
      ((Finset.Icc 1 M).filter (fun n => Nat.Coprime n Q)).card ≤ (M / Q + 1) * Nat.totient Q := by
    intro M
    have hcov : (Finset.Icc 1 M).filter (fun n => Nat.Coprime n Q) ⊆
        (Finset.range (M / Q + 1)).biUnion (fun b =>
          ((Finset.range Q).filter (fun r => Nat.Coprime r Q)).image (fun r => b * Q + r)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image] at hn ⊢
      refine ⟨n / Q, Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2), n % Q,
        ⟨Nat.mod_lt n hQ_pos, ?_⟩, ?_⟩
      · exact (modEq_coprime_iff (Nat.mod_modEq n Q)).mpr hn.2
      · rw [mul_comm]; exact Nat.div_add_mod n Q
    calc ((Finset.Icc 1 M).filter (fun n => Nat.Coprime n Q)).card
        ≤ ((Finset.range (M / Q + 1)).biUnion (fun b =>
            ((Finset.range Q).filter (fun r => Nat.Coprime r Q)).image (fun r => b * Q + r))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ _b ∈ Finset.range (M / Q + 1),
            (((Finset.range Q).filter (fun r => Nat.Coprime r Q)).image (fun r => _b * Q + r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ Finset.range (M / Q + 1), Nat.totient Q := by
          refine Finset.sum_le_sum fun b _ => ?_
          calc (((Finset.range Q).filter (fun r => Nat.Coprime r Q)).image (fun r => b * Q + r)).card
              ≤ ((Finset.range Q).filter (fun r => Nat.Coprime r Q)).card := Finset.card_image_le
            _ = Nat.totient Q := by
                rw [Nat.totient_eq_card_coprime]
                congr 1; ext r; simp only [Finset.mem_filter, Nat.coprime_comm]
      _ = (M / Q + 1) * Nat.totient Q := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hphi_le : (phiRough x y : ℝ) ≤ ((⌊x⌋₊ / Q : ℕ) : ℝ) * (Nat.totient Q : ℝ) + (Nat.totient Q : ℝ) := by
    have h1 : phiRough x y ≤ (⌊x⌋₊ / Q + 1) * Nat.totient Q :=
      (Finset.card_le_card hsub).trans (hcop_le ⌊x⌋₊)
    have h2 : (phiRough x y : ℝ) ≤ (((⌊x⌋₊ / Q + 1) * Nat.totient Q : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  have hdiv_le : ((⌊x⌋₊ / Q : ℕ) : ℝ) ≤ x / (Q : ℝ) := by
    have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
    rw [le_div_iff₀ hQ_posR]
    have h1 : (⌊x⌋₊ / Q) * Q ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ Q
    have h2 : ((⌊x⌋₊ / Q : ℕ) : ℝ) * (Q : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le hx_pos.le)
  have htot_le_Q : (Nat.totient Q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
  have hQ_div_x : (Q : ℝ) / x ≤ ε / 2 := by
    have h1 : 2 * (Q : ℝ) / ε < x := by
      have := (le_max_right _ _).trans hy
      linarith
    rw [div_le_iff₀ hx_pos]
    have h2 : 2 * (Q : ℝ) < ε * x := by linarith [(div_lt_iff₀ hε).mp h1]
    linarith
  rw [div_le_iff₀ hx_pos]
  have htot_nn : (0 : ℝ) ≤ (Nat.totient Q : ℝ) := by positivity
  have hmain : (x / (Q : ℝ)) * (Nat.totient Q : ℝ) = x * ((Nat.totient Q : ℝ) / (Q : ℝ)) := by ring
  have h1 : ((⌊x⌋₊ / Q : ℕ) : ℝ) * (Nat.totient Q : ℝ) ≤ x * (ε / 2) := by
    calc ((⌊x⌋₊ / Q : ℕ) : ℝ) * (Nat.totient Q : ℝ)
        ≤ (x / (Q : ℝ)) * (Nat.totient Q : ℝ) := mul_le_mul_of_nonneg_right hdiv_le htot_nn
      _ = x * ((Nat.totient Q : ℝ) / (Q : ℝ)) := hmain
      _ ≤ x * (ε / 2) := mul_le_mul_of_nonneg_left htot_div hx_pos.le
  have h2 : (Nat.totient Q : ℝ) ≤ x * (ε / 2) := by
    calc (Nat.totient Q : ℝ) ≤ (Q : ℝ) := htot_le_Q
      _ = x * ((Q : ℝ) / x) := by field_simp
      _ ≤ x * (ε / 2) := mul_le_mul_of_nonneg_left hQ_div_x hx_pos.le
  linarith

end GranvilleLumley
