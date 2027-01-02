module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting

public section

namespace GranvilleLumley.CRTInterchange

open Finset
open scoped BigOperators

def primorial (p : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range (p + 1)).filter Nat.Prime, q

def coprimeCount (N : ℕ) (x : ℤ) (y : ℕ) : ℕ :=
  ((Finset.Icc x (x + (y : ℤ))).filter (fun n => Int.gcd n N = 1)).card

noncomputable def maxCoprimeCount (N y : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ x : ℤ, c = coprimeCount N x y}

noncomputable def meanCoprimeCount (N y : ℕ) : ℝ :=
  ((y + 1 : ℕ) : ℝ) * (Nat.totient N : ℝ) / (N : ℝ)

def bandAvoidCount (x A B : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => n.Coprime (∏ q ∈ B.primesLE.filter (fun q => A < q), q))).card

theorem primorial_def (p : ℕ) :
    primorial p = ∏ q ∈ (Finset.range (p + 1)).filter Nat.Prime, q := by rfl

theorem coprimeCount_def (N : ℕ) (x : ℤ) (y : ℕ) :
    coprimeCount N x y = ((Finset.Icc x (x + (y : ℤ))).filter (fun n => Int.gcd n N = 1)).card := by rfl

theorem maxCoprimeCount_def (N y : ℕ) :
    maxCoprimeCount N y = sSup {c : ℕ | ∃ x : ℤ, c = coprimeCount N x y} := by rfl

theorem meanCoprimeCount_def (N y : ℕ) :
    meanCoprimeCount N y = ((y + 1 : ℕ) : ℝ) * (Nat.totient N : ℝ) / (N : ℝ) := by rfl

theorem bandAvoidCount_def (x A B : ℕ) :
    bandAvoidCount x A B =
      ((Finset.Icc 1 x).filter (fun n => n.Coprime (∏ q ∈ B.primesLE.filter (fun q => A < q), q))).card := by rfl

private lemma coprimeCount_le (N : ℕ) (x : ℤ) (y : ℕ) :
    coprimeCount N x y ≤ y + 1 := by
  calc coprimeCount N x y
      ≤ (Finset.Icc x (x + (y : ℤ))).card := Finset.card_filter_le _ _
    _ = y + 1 := by
        rw [Int.card_Icc]
        omega

lemma coprimeCount_le_maxCoprimeCount (N : ℕ) (x : ℤ) (y : ℕ) :
    coprimeCount N x y ≤ maxCoprimeCount N y := by
  apply le_csSup
  · refine ⟨y + 1, ?_⟩
    rintro c ⟨z, rfl⟩
    exact coprimeCount_le N z y
  · exact ⟨x, rfl⟩

lemma prod_primes_pos (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) : 0 < ∏ q ∈ S, q :=
  Finset.prod_pos fun q hq => (hS q hq).pos

lemma coprime_prod_disjoint {S T : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (hT : ∀ q ∈ T, q.Prime) (hd : Disjoint S T) :
    (∏ q ∈ S, q).Coprime (∏ q ∈ T, q) := by
  refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
  refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hd hp (heq ▸ hq)
  exact (Nat.coprime_primes (hS p hp) (hT q hq)).mpr hne

lemma div_totient_eq_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ((∏ q ∈ S, q : ℕ) : ℝ) / (Nat.totient (∏ q ∈ S, q) : ℝ) =
      ∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hps (heq ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hs]
    congr 1
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hp.one_lt.le
    rw [hsub]
    field_simp [hp_pos.ne', hp1_pos.ne']

private lemma modeq_coprime_iff {a b m : ℕ} (h : a ≡ b [MOD m]) :
    a.Coprime m ↔ b.Coprime m := by
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm a m, Nat.gcd_rec m a, h, ← Nat.gcd_rec m b, Nat.gcd_comm m b]

lemma card_shift_coprime {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ((Finset.range M).filter (fun r => (r + k).Coprime M)).card = Nat.totient M := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun r _ => (r + k) % M) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ hM, ?_⟩
    have h1 : (r + k) % M ≡ r + k [MOD M] := Nat.mod_modEq _ _
    exact ((modeq_coprime_iff h1).mpr hr.2).symm
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have h1 : r₁ + k ≡ r₂ + k [MOD M] := heq
    have h2 : r₁ ≡ r₂ [MOD M] := Nat.ModEq.add_right_cancel' k h1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at h2
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    let r := (y + (M - k % M)) % M
    have hkm : k % M ≤ M := le_of_lt (Nat.mod_lt k hM)
    have hstep : ((y + (M - k % M)) % M + k) % M = y % M := by
      rw [Nat.add_mod, Nat.mod_mod]
      have h2 : ((y + (M - k % M)) % M + k % M) % M = (y + (M - k % M) + k % M) % M := by
        rw [Nat.add_mod (y + (M - k % M)) (k % M) M, Nat.mod_mod]
      rw [h2, show y + (M - k % M) + k % M = y + M by omega, Nat.add_mod_right]
    refine ⟨r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hM, ?_⟩
      exact (modeq_coprime_iff hstep).mpr hy.2.symm
    · exact hstep.trans (Nat.mod_eq_of_lt hy.1)

private lemma crt_alg_cancel {p2 p21 M0 M1 Mf t0 t1 tf H maxC : ℝ} {diff Lmin : ℝ}
    (hp2 : 0 < p2) (hp21 : 0 < p21) (hM0 : 0 < M0) (hM1 : 0 < M1) (hMf : 0 < Mf)
    (ht0 : 0 < t0) (ht1 : 0 < t1) (htf : 0 < tf) (hH : 0 < H)
    (hcomb : tf * (diff * Lmin) ≤ H * Mf * maxC) :
    p2 / p21 * (M0 / t0) * (M1 / t1) * (diff / p2) * (Lmin / H) ≤
      maxC / (p21 * (t0 * t1 * tf) / (M0 * M1 * Mf)) := by
  have hmean : 0 < p21 * (t0 * t1 * tf) / (M0 * M1 * Mf) := by positivity
  rw [le_div_iff₀ hmean]
  have hsimp :
      p2 / p21 * (M0 / t0) * (M1 / t1) * (diff / p2) * (Lmin / H) *
        (p21 * (t0 * t1 * tf) / (M0 * M1 * Mf)) =
      tf * (diff * Lmin) / (H * Mf) := by
    field_simp [hp2.ne', hp21.ne', ht0.ne', ht1.ne', htf.ne', hM0.ne', hM1.ne', hMf.ne', hH.ne']
  rw [hsimp, div_le_iff₀ (mul_pos hH hMf)]
  linarith

theorem crt_two_band_finite_lower_bound {p K1 K2 Kmin H : ℕ}
    (hp : 2 ≤ p) (hK : K2 ≤ K1) (hK1 : K1 ≤ p) (_hKmin : Kmin ≤ p ^ 2) (hH : 0 < H)
    {Lmin : ℝ} (hLmin_nn : 0 ≤ Lmin)
    (hLmin : ∀ k ∈ Finset.Icc (Kmin + 1) (p ^ 2),
      Lmin ≤ (bandAvoidCount (k + H) K2 K1 : ℝ) - (bandAvoidCount k K2 K1 : ℝ)) :
    let M0 := ∏ q ∈ p.primesLE.filter (fun q => K1 < q), q
    let M1 := ∏ q ∈ K1.primesLE.filter (fun q => K2 < q), q
    ((p ^ 2 : ℕ) : ℝ) / ((p ^ 2 + 1 : ℕ) : ℝ) *
      ((M0 : ℝ) / (Nat.totient M0 : ℝ)) *
      ((M1 : ℝ) / (Nat.totient M1 : ℝ)) *
      (((bandAvoidCount (p ^ 2) K1 p : ℝ) - (Kmin : ℝ)) / ((p ^ 2 : ℕ) : ℝ)) *
      (Lmin / (H : ℝ)) ≤
      (maxCoprimeCount (primorial p) (p ^ 2) : ℝ) / meanCoprimeCount (primorial p) (p ^ 2) := by
  intro M0 M1
  let P0 := p.primesLE.filter (fun q => K1 < q)
  let P1 := K1.primesLE.filter (fun q => K2 < q)
  let Pf := K2.primesLE
  let Mf := ∏ q ∈ Pf, q
  have hP0_p : ∀ q ∈ P0, q.Prime := fun q hq => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
  have hP1_p : ∀ q ∈ P1, q.Prime := fun q hq => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
  have hPf_p : ∀ q ∈ Pf, q.Prime := fun q hq => (Nat.mem_primesLE.mp hq).2
  have hd01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun q h0 h1 => by
    have ha := (Finset.mem_filter.mp h0).2
    have hb := (Nat.mem_primesLE.mp (Finset.mem_filter.mp h1).1).1
    omega
  have hd0f : Disjoint P0 Pf := Finset.disjoint_left.mpr fun q h0 hf => by
    have ha := (Finset.mem_filter.mp h0).2
    have hb := (Nat.mem_primesLE.mp hf).1
    omega
  have hd1f : Disjoint P1 Pf := Finset.disjoint_left.mpr fun q h1 hf => by
    have ha := (Finset.mem_filter.mp h1).2
    have hb := (Nat.mem_primesLE.mp hf).1
    omega
  have hunion : P0 ∪ P1 ∪ Pf = p.primesLE := by
    ext q
    simp only [P0, P1, Pf, Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ((⟨⟨hle, hqp⟩, _⟩ | ⟨⟨hle, hqp⟩, _⟩) | ⟨hle, hqp⟩) <;> exact ⟨by omega, hqp⟩
    · rintro ⟨hle, hqp⟩
      by_cases h1 : K1 < q
      · exact Or.inl (Or.inl ⟨⟨hle, hqp⟩, h1⟩)
      · by_cases h2 : K2 < q
        · exact Or.inl (Or.inr ⟨⟨by omega, hqp⟩, h2⟩)
        · exact Or.inr ⟨by omega, hqp⟩
  have hprim_eq : primorial p = M0 * M1 * Mf := by
    have hple : (Finset.range (p + 1)).filter Nat.Prime = p.primesLE :=
      (Nat.primesLE_eq_filter_range p).symm
    change ∏ q ∈ (Finset.range (p + 1)).filter Nat.Prime, q = M0 * M1 * Mf
    rw [hple, ← hunion, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd0f, hd1f⟩),
      Finset.prod_union hd01]
  have hcop01 : M0.Coprime M1 := coprime_prod_disjoint hP0_p hP1_p hd01
  have hcop0f : M0.Coprime Mf := coprime_prod_disjoint hP0_p hPf_p hd0f
  have hcop1f : M1.Coprime Mf := coprime_prod_disjoint hP1_p hPf_p hd1f
  have hcop01f : (M0 * M1).Coprime Mf := hcop0f.mul_left hcop1f
  have hM0_pos : 0 < M0 := prod_primes_pos P0 hP0_p
  have hM1_pos : 0 < M1 := prod_primes_pos P1 hP1_p
  have hMf_pos : 0 < Mf := prod_primes_pos Pf hPf_p
  have hN_pos : 0 < primorial p := by rw [hprim_eq]; positivity
  have hpair_le : ∀ h ∈ Finset.Icc 1 H, ∀ r ∈ Finset.range Mf,
      ((Finset.Icc 1 (p ^ 2)).filter
        (fun k => k.Coprime M0 ∧ (k + h).Coprime M1 ∧ (r + k).Coprime Mf)).card ≤
      maxCoprimeCount (primorial p) (p ^ 2) := by
    intro h _ r _
    obtain ⟨X01, hX0, hX1⟩ := Nat.chineseRemainder hcop01 0 h
    obtain ⟨X, hX01, hXf⟩ := Nat.chineseRemainder hcop01f X01 r
    have hXM0 : X ≡ 0 [MOD M0] := (hX01.of_dvd (dvd_mul_right M0 M1)).trans hX0
    have hXM1 : X ≡ h [MOD M1] := (hX01.of_dvd (dvd_mul_left M1 M0)).trans hX1
    calc ((Finset.Icc 1 (p ^ 2)).filter
            (fun k => k.Coprime M0 ∧ (k + h).Coprime M1 ∧ (r + k).Coprime Mf)).card
        ≤ coprimeCount (primorial p) (X : ℤ) (p ^ 2) := by
          unfold coprimeCount
          refine Finset.card_le_card_of_injOn (fun k : ℕ => (X : ℤ) + (k : ℤ)) ?_ ?_
          · intro k hk
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hk ⊢
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have heq_z : (X : ℤ) + (k : ℤ) = ((X + k : ℕ) : ℤ) := (Int.natCast_add X k).symm
            rw [heq_z, Int.gcd_natCast_natCast, hprim_eq]
            change (X + k).Coprime (M0 * M1 * Mf)
            refine ((Nat.Coprime.mul_right ?_ ?_).mul_right ?_)
            · have h0 : X + k ≡ k [MOD M0] := by simpa using hXM0.add_right k
              exact (modeq_coprime_iff h0).mpr hk.2.1
            · have h1 : X + k ≡ k + h [MOD M1] := by
                have := hXM1.add_right k; rwa [Nat.add_comm h k] at this
              exact (modeq_coprime_iff h1).mpr hk.2.2.1
            · have hf : X + k ≡ r + k [MOD Mf] := hXf.add_right k
              exact (modeq_coprime_iff hf).mpr hk.2.2.2
          · intro k₁ _ k₂ _ heq
            exact_mod_cast add_left_cancel heq
      _ ≤ maxCoprimeCount (primorial p) (p ^ 2) :=
          coprimeCount_le_maxCoprimeCount (primorial p) (X : ℤ) (p ^ 2)
  have hsum_nat :
      Nat.totient Mf * ∑ k ∈ (Finset.Icc 1 (p ^ 2)).filter (fun k => k.Coprime M0),
        ((Finset.Icc 1 H).filter (fun h => (k + h).Coprime M1)).card ≤
      H * Mf * maxCoprimeCount (primorial p) (p ^ 2) := by
    have hrhs : ∑ _h ∈ Finset.Icc 1 H, ∑ _r ∈ Finset.range Mf,
        maxCoprimeCount (primorial p) (p ^ 2) =
        H * Mf * maxCoprimeCount (primorial p) (p ^ 2) := by
      simp [Nat.card_Icc, mul_assoc]
    rw [← hrhs]
    calc Nat.totient Mf * ∑ k ∈ (Finset.Icc 1 (p ^ 2)).filter (fun k => k.Coprime M0),
            ((Finset.Icc 1 H).filter (fun h => (k + h).Coprime M1)).card
        = ∑ k ∈ Finset.Icc 1 (p ^ 2), ∑ h ∈ Finset.Icc 1 H, ∑ r ∈ Finset.range Mf,
            if k.Coprime M0 ∧ (k + h).Coprime M1 ∧ (r + k).Coprime Mf then 1 else 0 := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk0 : k.Coprime M0
          · rw [ite_eq_left_iff.mpr (fun h => absurd hk0 h), Finset.card_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            by_cases hkh1 : (k + h).Coprime M1
            · rw [ite_eq_left_iff.mpr (fun h => absurd hkh1 h), mul_one,
                ← card_shift_coprime hMf_pos k, Finset.card_filter]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hrk : (r + k).Coprime Mf
              · rw [ite_eq_left_iff.mpr (fun h => absurd hrk h),
                    ite_eq_left_iff.mpr (fun h => absurd ⟨hk0, hkh1, hrk⟩ h)]
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hrk),
                    ite_eq_right_iff.mpr (fun h => absurd h.2.2 hrk)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hkh1), mul_zero]
              symm; exact Finset.sum_eq_zero fun r _ =>
                ite_eq_right_iff.mpr fun h => absurd h.2.1 hkh1
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hk0)]
            symm; exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun r _ =>
              ite_eq_right_iff.mpr fun h => absurd h.1 hk0
      _ = ∑ h ∈ Finset.Icc 1 H, ∑ r ∈ Finset.range Mf,
            ((Finset.Icc 1 (p ^ 2)).filter
              (fun k => k.Coprime M0 ∧ (k + h).Coprime M1 ∧ (r + k).Coprime Mf)).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ h ∈ Finset.Icc 1 H, ∑ r ∈ Finset.range Mf,
            maxCoprimeCount (primorial p) (p ^ 2) :=
          Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun r hr => hpair_le h hh r hr
  have hinner_eq : ∀ k : ℕ,
      ((Finset.Icc 1 H).filter (fun h => (k + h).Coprime M1)).card + bandAvoidCount k K2 K1 =
      bandAvoidCount (k + H) K2 K1 := by
    intro k
    unfold bandAvoidCount
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (k + H)) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by
        simp only [Finset.mem_Icc] at h1 h2; omega
    have hun : Finset.Icc 1 k ∪ Finset.Icc (k + 1) (k + H) = Finset.Icc 1 (k + H) := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hbij : ((Finset.Icc 1 H).filter (fun h => (k + h).Coprime M1)).card =
        ((Finset.Icc (k + 1) (k + H)).filter (fun n => n.Coprime M1)).card := by
      refine Finset.card_bij (fun h _ => k + h) ?_ ?_ ?_
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; exact ⟨by omega, hh.2⟩
      · intro h₁ _ h₂ _ heq; omega
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        refine ⟨n - k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hadd : k + (n - k) = n := by omega
        exact ⟨by omega, by rw [hadd]; exact hn.2⟩
    rw [hbij, add_comm, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj), ← Finset.filter_union, hun]
  have houter_lb :
      ((bandAvoidCount (p ^ 2) K1 p : ℝ) - (Kmin : ℝ)) * Lmin ≤
      ∑ k ∈ (Finset.Icc 1 (p ^ 2)).filter (fun k => k.Coprime M0),
        (((Finset.Icc 1 H).filter (fun h => (k + h).Coprime M1)).card : ℝ) := by
    let S_all := (Finset.Icc 1 (p ^ 2)).filter (fun k => k.Coprime M0)
    let S_hi := (Finset.Icc (Kmin + 1) (p ^ 2)).filter (fun k => k.Coprime M0)
    have hsub : S_hi ⊆ S_all := fun k hk => by
      simp only [S_hi, S_all, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨by omega, hk.2⟩
    have hcard_lb : (bandAvoidCount (p ^ 2) K1 p : ℝ) - (Kmin : ℝ) ≤ (S_hi.card : ℝ) := by
      have hdiff_sub : S_all \ S_hi ⊆ Finset.Icc 1 Kmin := fun k hk => by
        simp only [S_all, S_hi, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        omega
      have hc1 : (S_all \ S_hi).card ≤ Kmin := by
        calc (S_all \ S_hi).card ≤ (Finset.Icc 1 Kmin).card := Finset.card_le_card hdiff_sub
          _ = Kmin := by simp [Nat.card_Icc]
      have hc2 : S_all.card = (S_all \ S_hi).card + S_hi.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          Nat.sub_add_cancel (Finset.card_le_card hsub)]
      have hba : bandAvoidCount (p ^ 2) K1 p = S_all.card := rfl
      rw [hba]
      have : (S_all.card : ℝ) = ((S_all \ S_hi).card : ℝ) + (S_hi.card : ℝ) := by exact_mod_cast hc2
      have : ((S_all \ S_hi).card : ℝ) ≤ (Kmin : ℝ) := by exact_mod_cast hc1
      linarith
    calc ((bandAvoidCount (p ^ 2) K1 p : ℝ) - (Kmin : ℝ)) * Lmin
        ≤ (S_hi.card : ℝ) * Lmin := mul_le_mul_of_nonneg_right hcard_lb hLmin_nn
      _ = ∑ _k ∈ S_hi, Lmin := by simp
      _ ≤ ∑ k ∈ S_hi, (((Finset.Icc 1 H).filter (fun h => (k + h).Coprime M1)).card : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkI : k ∈ Finset.Icc (Kmin + 1) (p ^ 2) := (Finset.mem_filter.mp hk).1
          have heq := hinner_eq k
          have hcast : (((Finset.Icc 1 H).filter (fun h => (k + h).Coprime M1)).card : ℝ) =
              (bandAvoidCount (k + H) K2 K1 : ℝ) - (bandAvoidCount k K2 K1 : ℝ) := by
            have hsum_cast : (((Finset.Icc 1 H).filter (fun h => (k + h).Coprime M1)).card : ℝ) +
                (bandAvoidCount k K2 K1 : ℝ) = (bandAvoidCount (k + H) K2 K1 : ℝ) := by
              exact_mod_cast heq
            linarith only [hsum_cast]
          rw [hcast]
          exact hLmin k hkI
      _ ≤ ∑ k ∈ S_all, (((Finset.Icc 1 H).filter (fun h => (k + h).Coprime M1)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  have hsum_r : (Nat.totient Mf : ℝ) *
      ∑ k ∈ (Finset.Icc 1 (p ^ 2)).filter (fun k => k.Coprime M0),
        (((Finset.Icc 1 H).filter (fun h => (k + h).Coprime M1)).card : ℝ) ≤
      (H : ℝ) * (Mf : ℝ) * (maxCoprimeCount (primorial p) (p ^ 2) : ℝ) := by
    exact_mod_cast hsum_nat
  have htot_eq : Nat.totient (primorial p) = Nat.totient M0 * Nat.totient M1 * Nat.totient Mf := by
    rw [hprim_eq, Nat.totient_mul hcop01f, Nat.totient_mul hcop01]
  have htot0_pos : (0 : ℝ) < Nat.totient M0 := by exact_mod_cast Nat.totient_pos.mpr hM0_pos
  have htot1_pos : (0 : ℝ) < Nat.totient M1 := by exact_mod_cast Nat.totient_pos.mpr hM1_pos
  have htotf_pos : (0 : ℝ) < Nat.totient Mf := by exact_mod_cast Nat.totient_pos.mpr hMf_pos
  have hM0_r : (0 : ℝ) < M0 := by exact_mod_cast hM0_pos
  have hM1_r : (0 : ℝ) < M1 := by exact_mod_cast hM1_pos
  have hMf_r : (0 : ℝ) < Mf := by exact_mod_cast hMf_pos
  have hH_r : (0 : ℝ) < H := by exact_mod_cast hH
  have hp2_r : (0 : ℝ) < (p ^ 2 : ℕ) := by exact_mod_cast (by positivity : 0 < p ^ 2)
  have hp21_r : (0 : ℝ) < (p ^ 2 + 1 : ℕ) := by positivity
  have hcomb : (Nat.totient Mf : ℝ) * (((bandAvoidCount (p ^ 2) K1 p : ℝ) - (Kmin : ℝ)) * Lmin) ≤
      (H : ℝ) * (Mf : ℝ) * (maxCoprimeCount (primorial p) (p ^ 2) : ℝ) :=
    (mul_le_mul_of_nonneg_left houter_lb htotf_pos.le).trans hsum_r
  unfold meanCoprimeCount
  rw [htot_eq, hprim_eq]
  rw [hprim_eq] at hcomb
  simp only [Nat.cast_mul]
  exact crt_alg_cancel hp2_r hp21_r hM0_r hM1_r hMf_r htot0_pos htot1_pos htotf_pos hH_r hcomb

end GranvilleLumley.CRTInterchange
