module

public import GranvilleLumley
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.LiminfLimsup

public section

namespace GranvilleLumley

open Filter Finset
open scoped Topology BigOperators

def primorial (p : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range (p + 1)).filter Nat.Prime, q

def coprimeCount (N : ℕ) (x : ℤ) (y : ℕ) : ℕ :=
  ((Finset.Icc x (x + (y : ℤ))).filter (fun n => Int.gcd n N = 1)).card

noncomputable def maxCoprimeCount (N y : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ x : ℤ, c = coprimeCount N x y}

noncomputable def meanCoprimeCount (N y : ℕ) : ℝ :=
  ((y + 1 : ℕ) : ℝ) * (Nat.totient N : ℝ) / (N : ℝ)

noncomputable def normalisedMax (p : ℕ) : ℝ :=
  (maxCoprimeCount (primorial p) (p ^ 2) : ℝ) / meanCoprimeCount (primorial p) (p ^ 2)

noncomputable def granvilleLumleyCPlus : ℝ :=
  Filter.limsup normalisedMax (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime})

private lemma primorial_eq (p : ℕ) :
    primorial p = GranvilleLumley.CRTInterchange.primorial p := by
  rw [GranvilleLumley.CRTInterchange.primorial_def]; rfl

private lemma coprimeCount_eq (N : ℕ) (x : ℤ) (y : ℕ) :
    coprimeCount N x y = GranvilleLumley.CRTInterchange.coprimeCount N x y := by
  rw [GranvilleLumley.CRTInterchange.coprimeCount_def]; rfl

private lemma maxCoprimeCount_eq (N y : ℕ) :
    maxCoprimeCount N y = GranvilleLumley.CRTInterchange.maxCoprimeCount N y := by
  rw [GranvilleLumley.CRTInterchange.maxCoprimeCount_def]
  simp only [maxCoprimeCount, coprimeCount_eq]

private lemma meanCoprimeCount_eq (N y : ℕ) :
    meanCoprimeCount N y = GranvilleLumley.CRTInterchange.meanCoprimeCount N y := by
  rw [GranvilleLumley.CRTInterchange.meanCoprimeCount_def]; rfl

private lemma normalisedMax_eq (p : ℕ) :
    normalisedMax p =
      (GranvilleLumley.CRTInterchange.maxCoprimeCount
          (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2) : ℝ) /
        GranvilleLumley.CRTInterchange.meanCoprimeCount
          (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2) := by
  simp only [normalisedMax, primorial_eq, maxCoprimeCount_eq, meanCoprimeCount_eq]

private lemma tendsto_log_floor_rpow_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ => Real.log ((⌊(p : ℝ) ^ c⌋₊ : ℝ)) / Real.log (p : ℝ)) atTop (𝓝 c) := by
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
      linarith [Nat.lt_floor_add_one ((p : ℝ) ^ c)]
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

private lemma atTop_inf_prime_neBot :
    (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨p, hpN, hpp⟩ := Nat.exists_infinite_primes N
  exact ⟨p, hN p hpN, hpp⟩

private lemma granville_lumley_c_plus_ge_of_profiles
    {tgt t1 A1 t3 U0 U1max U1 g0_val p1 E1 : ℝ}
    (ht1_pos : 0 < t1) (ht1_lt1 : t1 < 1)
    (hA1_pos : 0 < A1) (hA1_lt1 : A1 < 1)
    (ht3_pos : 0 < t3) (ht3_lt : t3 < t1) (ht3_ratio : t3 / t1 = A1)
    (hU0_ge : 2 ≤ U0) (hU1_eq : 2 / t1 = U1) (hU1_lt : U1 < U1max)
    (hU1_ge : A1 / 2 < U1) (hU1max_ge : 1 ≤ U1max)
    (hE1_nn : 0 ≤ E1) (hg0_pos : 0 < g0_val)
    (hb1_pos : 0 < 2 * (p1 - E1) - (p1 + E1))
    (hstrict : tgt < (1 / t1) * g0_val * ((1 / A1) * (2 * (p1 - E1) - (p1 + E1))))
    (P0_lo P0_hi : GranvilleLumley.VolterraComparison.VolterraProfile t1 U0)
    (hP0_init : ∀ u, 0 ≤ u → u ≤ t1 → P0_lo.val u ≤ 1 ∧ 1 ≤ P0_hi.val u)
    (hP0_sub : ∀ u, t1 ≤ u → u ≤ U0 →
      u * P0_lo.val u ≤ GranvilleLumley.VolterraComparison.bandOp t1 P0_lo.anti u)
    (hP0_sup : ∀ u, t1 ≤ u → u ≤ U0 →
      GranvilleLumley.VolterraComparison.bandOp t1 P0_hi.anti u ≤ u * P0_hi.val u)
    (hP0_at2 : g0_val ≤ P0_lo.val 2)
    (P1_lo P1_hi : GranvilleLumley.VolterraComparison.VolterraProfile A1 U1max)
    (hP1_init : ∀ u, 0 ≤ u → u ≤ A1 → P1_lo.val u ≤ 1 ∧ 1 ≤ P1_hi.val u)
    (hP1_sub : ∀ u, A1 ≤ u → u ≤ U1max →
      u * P1_lo.val u ≤ GranvilleLumley.VolterraComparison.bandOp A1 P1_lo.anti u)
    (hP1_sup : ∀ u, A1 ≤ u → u ≤ U1max →
      GranvilleLumley.VolterraComparison.bandOp A1 P1_hi.anti u ≤ u * P1_hi.val u)
    (hP1_lo : p1 - E1 ≤ P1_lo.val U1) (hP1_hi : P1_hi.val U1 ≤ p1 + E1) :
    tgt ≤ granvilleLumleyCPlus := by
  let b1_val : ℝ := 2 * (p1 - E1) - (p1 + E1)
  have hF_at : tgt < (1 / t1) * (1 / A1) * g0_val * b1_val := by
    have hrearr : (1 / t1) * (1 / A1) * g0_val * b1_val =
        (1 / t1) * g0_val * ((1 / A1) * b1_val) := by ring
    linarith only [hstrict, hrearr]
  have hcont_eps : Continuous (fun e : ℝ => (1 / t1) * (1 / A1) * (g0_val - 2 * e) * (b1_val - 4 * e)) := by
    fun_prop
  have h_open : ∀ᶠ e in 𝓝 (0 : ℝ), tgt < (1 / t1) * (1 / A1) * (g0_val - 2 * e) * (b1_val - 4 * e) := by
    refine (hcont_eps.tendsto 0).eventually (lt_mem_nhds ?_)
    simpa [sub_zero] using hF_at
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp h_open
  let eps : ℝ := min (r₀ / 2) (min (g0_val / 8) (min (b1_val / 16) (1 / 4)))
  have heps_pos : 0 < eps := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have heps_lt_r0 : dist eps 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos heps_pos]
    have h1 : eps ≤ r₀ / 2 := min_le_left _ _
    linarith only [h1, hr₀_pos]
  have hstrict_eps : tgt < (1 / t1) * (1 / A1) * (g0_val - 2 * eps) * (b1_val - 4 * eps) := hr₀ heps_lt_r0
  have hb1_eps_pos : 0 < b1_val - 4 * eps := by
    have h1 : eps ≤ b1_val / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [hb1_pos, h1]
  let K1 : ℕ → ℕ := fun p => ⌊(p : ℝ) ^ t1⌋₊
  let K2 : ℕ → ℕ := fun p => ⌊(p : ℝ) ^ t3⌋₊
  let Kmin : ℕ → ℕ := fun p => ⌊eps * ((p ^ 2 : ℕ) : ℝ)⌋₊
  have heul0 : Tendsto (fun p : ℕ =>
      GranvilleLumley.MertensBand.bandEulerInv (K1 p) p) atTop (𝓝 (1 / t1)) := by
    have h := GranvilleLumley.MertensBand.bandEulerInv_tendsto ht1_pos ht1_lt1
    refine h.congr' ?_
    filter_upwards with p
    simp [K1]
  have heul1 : Tendsto (fun p : ℕ =>
      GranvilleLumley.MertensBand.bandEulerInv (K2 p) (K1 p)) atTop (𝓝 (1 / A1)) := by
    have h := GranvilleLumley.MertensBand.bandEulerInv_tendsto ht3_pos ht3_lt
    have hrat : t1 / t3 = 1 / A1 := by
      rw [← ht3_ratio]; field_simp [ht1_pos.ne', ht3_pos.ne']
    rwa [hrat] at h
  have hp2_ratio : Tendsto (fun p : ℕ => ((p ^ 2 : ℕ) : ℝ) / ((p ^ 2 + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hpow2 : Tendsto (fun p : ℕ => ((p ^ 2 : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun p : ℕ => (p : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      exact h1.congr fun p => (Nat.cast_pow p 2).symm
    have hinv : Tendsto (fun p : ℕ => (1 : ℝ) / ((p ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow2
    have hden : Tendsto (fun p : ℕ => 1 + (1 : ℝ) / ((p ^ 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    have hq := tendsto_const_nhds (x := (1 : ℝ)) |>.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp1
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      positivity
    have hp21 : (0 : ℝ) < (p : ℝ) ^ 2 + 1 := by linarith only [hp2]
    dsimp only [Pi.div_apply]
    push_cast
    field_simp [hp2.ne', hp21.ne']
  have hprod_tendsto : Tendsto (fun p : ℕ =>
      ((p ^ 2 : ℕ) : ℝ) / ((p ^ 2 + 1 : ℕ) : ℝ) *
        GranvilleLumley.MertensBand.bandEulerInv (K1 p) p *
        GranvilleLumley.MertensBand.bandEulerInv (K2 p) (K1 p) *
        (g0_val - 2 * eps) * (b1_val - 4 * eps))
      atTop (𝓝 (1 * (1 / t1) * (1 / A1) * (g0_val - 2 * eps) * (b1_val - 4 * eps))) :=
    (((hp2_ratio.mul heul0).mul heul1).mul tendsto_const_nhds).mul tendsto_const_nhds
  have hev_prod : ∀ᶠ p : ℕ in atTop,
      tgt ≤ ((p ^ 2 : ℕ) : ℝ) / ((p ^ 2 + 1 : ℕ) : ℝ) *
        GranvilleLumley.MertensBand.bandEulerInv (K1 p) p *
        GranvilleLumley.MertensBand.bandEulerInv (K2 p) (K1 p) *
        (g0_val - 2 * eps) * (b1_val - 4 * eps) := by
    filter_upwards [hprod_tendsto.eventually (lt_mem_nhds (by simpa [one_mul] using hstrict_eps))] with p hp
    exact hp.le
  have hB0_comp := GranvilleLumley.VolterraComparison.bandDensity_comparison
    ht1_pos ht1_lt1 (by linarith only [hU0_ge] : (1 : ℝ) ≤ U0) P0_lo P0_hi
    (fun u h1 h2 => (hP0_init u h1 h2).1) (fun u h1 h2 => (hP0_init u h1 h2).2)
    hP0_sub hP0_sup tendsto_natCast_atTop_atTop (tendsto_log_floor_rpow_div_log ht1_pos) eps heps_pos
  have hK1_top : Tendsto (fun p : ℕ => (K1 p : ℝ)) atTop atTop := by
    have hpt1 : Tendsto (fun p : ℕ => (p : ℝ) ^ t1) atTop atTop :=
      (tendsto_rpow_atTop ht1_pos).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ (hpt1.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards with p
    linarith [Nat.lt_floor_add_one ((p : ℝ) ^ t1)]
  have hK2_ratio : Tendsto (fun p : ℕ => Real.log (K2 p : ℝ) / Real.log (K1 p : ℝ)) atTop (𝓝 A1) := by
    have hq := (tendsto_log_floor_rpow_div_log ht3_pos).div (tendsto_log_floor_rpow_div_log ht1_pos) ht1_pos.ne'
    rw [ht3_ratio] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with p hp2
    have hlp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
    dsimp only [Pi.div_apply, K1, K2]
    field_simp [hlp_ne]
  let L1 : ℝ := max P1_lo.lip P1_hi.lip + 1
  have hL1_pos : 0 < L1 := by
    have h1 : 0 ≤ max P1_lo.lip P1_hi.lip := le_trans P1_lo.lip_nonneg (le_max_left _ _)
    linarith only [h1]
  let δ1 : ℝ := min ((U1max - U1) / 2) (min ((U1 - A1 / 2) / 2) (eps / (2 * L1)))
  have hδ1_pos : 0 < δ1 := lt_min (by linarith only [hU1_lt]) (lt_min (by linarith only [hU1_ge]) (by positivity))
  have hB1_comp := GranvilleLumley.VolterraComparison.bandDensity_comparison
    hA1_pos hA1_lt1 hU1max_ge P1_lo P1_hi
    (fun u h1 h2 => (hP1_init u h1 h2).1) (fun u h1 h2 => (hP1_init u h1 h2).2)
    hP1_sub hP1_sup hK1_top hK2_ratio (eps / 2) (by positivity)
  have hlog_const_ratio : ∀ c : ℝ, 0 < c →
      Tendsto (fun p : ℕ => Real.log (c * ((p ^ 2 : ℕ) : ℝ)) / Real.log (K1 p : ℝ)) atTop (𝓝 U1) := by
    intro c hc
    have hlogp : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun p : ℕ => Real.log (c * ((p ^ 2 : ℕ) : ℝ)) / Real.log (p : ℝ)) atTop (𝓝 2) := by
      have h1 : Tendsto (fun p : ℕ => Real.log c / Real.log (p : ℝ) + 2) atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds.div_atTop hlogp).add tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with p hp2
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hlp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
      rw [Nat.cast_pow, Real.log_mul hc.ne' (pow_pos hp_pos 2).ne', Real.log_pow]
      push_cast; field_simp [hlp_ne]
    have hq := hnum.div (tendsto_log_floor_rpow_div_log ht1_pos) ht1_pos.ne'
    rw [hU1_eq] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with p hp2
    have hlp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
    dsimp only [Pi.div_apply, K1]
    field_simp [hlp_ne]
  have hev_lo_u := (hlog_const_ratio eps heps_pos).eventually (Metric.ball_mem_nhds U1 hδ1_pos)
  have hev_hi_u := (hlog_const_ratio 2 (by norm_num)).eventually (Metric.ball_mem_nhds U1 hδ1_pos)
  have hev_lb : ∀ᶠ p : ℕ in atTop, tgt ≤ normalisedMax p := by
    filter_upwards [eventually_ge_atTop 4, hK1_top.eventually_ge_atTop 2,
      hev_prod, hB0_comp, hB1_comp, hev_lo_u, hev_hi_u] with p hp4 hK1_2 hpr hB0 hB1 hulo huhi
    have hp1_r : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    have hK2_le_K1 : K2 p ≤ K1 p :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hp1_r ht3_lt.le)
    have hK1_le_p : K1 p ≤ p := by
      have h1 : (p : ℝ) ^ t1 ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1_r ht1_lt1.le
      rw [Real.rpow_one] at h1
      exact Nat.floor_le_of_le h1
    have hKmin_le : Kmin p ≤ p ^ 2 := by
      have heps1 : eps ≤ 1 := ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (by norm_num)
      have hp2_nn : (0 : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by positivity
      have h1 : eps * ((p ^ 2 : ℕ) : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right heps1 hp2_nn
      exact Nat.floor_le_of_le h1
    have hK1_pos : (0 : ℝ) < K1 p := by linarith only [hK1_2]
    have hlogK1_pos : 0 < Real.log (K1 p : ℝ) := Real.log_pos (by linarith only [hK1_2])
    have hLmin_all : ∀ k ∈ Finset.Icc (Kmin p + 1) (p ^ 2),
        ((p ^ 2 : ℕ) : ℝ) * (b1_val - 4 * eps) ≤
          (GranvilleLumley.CRTInterchange.bandAvoidCount (k + p ^ 2) (K2 p) (K1 p) : ℝ) -
          (GranvilleLumley.CRTInterchange.bandAvoidCount k (K2 p) (K1 p) : ℝ) := by
      intro k hk
      have hk_lo : Kmin p + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_hi : k ≤ p ^ 2 := (Finset.mem_Icc.mp hk).2
      have hk_r_le : (k : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk_hi
      have hp2_nn : (0 : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by positivity
      have hk_gt_eps : eps * ((p ^ 2 : ℕ) : ℝ) < (k : ℝ) := by
        have h1 : eps * ((p ^ 2 : ℕ) : ℝ) < (Kmin p : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (Kmin p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_lo
        linarith only [h1, h2]
      have hk_pos : (0 : ℝ) < k := lt_trans (by positivity) hk_gt_eps
      have hkp2_pos : (0 : ℝ) < (k + p ^ 2 : ℕ) := by positivity
      let uk : ℝ := Real.log (k : ℝ) / Real.log (K1 p : ℝ)
      let ukh : ℝ := Real.log ((k + p ^ 2 : ℕ) : ℝ) / Real.log (K1 p : ℝ)
      have hlo_d : |Real.log (eps * ((p ^ 2 : ℕ) : ℝ)) / Real.log (K1 p : ℝ) - U1| < δ1 := by
        simpa [Real.dist_eq] using hulo
      have hhi_d : |Real.log (2 * ((p ^ 2 : ℕ) : ℝ)) / Real.log (K1 p : ℝ) - U1| < δ1 := by
        simpa [Real.dist_eq] using huhi
      have huk_dist : |uk - U1| < δ1 := by
        have h1 : Real.log (eps * ((p ^ 2 : ℕ) : ℝ)) ≤ Real.log (k : ℝ) :=
          Real.log_le_log (by positivity) hk_gt_eps.le
        have h2 : Real.log (k : ℝ) ≤ Real.log (2 * ((p ^ 2 : ℕ) : ℝ)) :=
          Real.log_le_log hk_pos (by linarith only [hk_r_le, hp2_nn])
        have h3 : Real.log (eps * ((p ^ 2 : ℕ) : ℝ)) / Real.log (K1 p : ℝ) ≤ uk :=
          div_le_div_of_nonneg_right h1 hlogK1_pos.le
        have h4 : uk ≤ Real.log (2 * ((p ^ 2 : ℕ) : ℝ)) / Real.log (K1 p : ℝ) :=
          div_le_div_of_nonneg_right h2 hlogK1_pos.le
        rw [abs_lt]
        exact ⟨by linarith only [h3, (abs_lt.mp hlo_d).1], by linarith only [h4, (abs_lt.mp hhi_d).2]⟩
      have hukh_dist : |ukh - U1| < δ1 := by
        have hkp2_eq : ((k + p ^ 2 : ℕ) : ℝ) = (k : ℝ) + ((p ^ 2 : ℕ) : ℝ) := Nat.cast_add k (p ^ 2)
        have h1 : Real.log (eps * ((p ^ 2 : ℕ) : ℝ)) ≤ Real.log ((k + p ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by rw [hkp2_eq]; linarith only [hk_gt_eps, hp2_nn])
        have h2 : Real.log ((k + p ^ 2 : ℕ) : ℝ) ≤ Real.log (2 * ((p ^ 2 : ℕ) : ℝ)) :=
          Real.log_le_log hkp2_pos (by rw [hkp2_eq]; linarith only [hk_r_le])
        have h3 : Real.log (eps * ((p ^ 2 : ℕ) : ℝ)) / Real.log (K1 p : ℝ) ≤ ukh :=
          div_le_div_of_nonneg_right h1 hlogK1_pos.le
        have h4 : ukh ≤ Real.log (2 * ((p ^ 2 : ℕ) : ℝ)) / Real.log (K1 p : ℝ) :=
          div_le_div_of_nonneg_right h2 hlogK1_pos.le
        rw [abs_lt]
        exact ⟨by linarith only [h3, (abs_lt.mp hlo_d).1], by linarith only [h4, (abs_lt.mp hhi_d).2]⟩
      have hδ1_hi : δ1 ≤ (U1max - U1) / 2 := min_le_left _ _
      have hδ1_lo : δ1 ≤ (U1 - A1 / 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ1_lip : δ1 ≤ eps / (2 * L1) := (min_le_right _ _).trans (min_le_right _ _)
      have huk_in : A1 / 2 ≤ uk ∧ uk ≤ U1max :=
        ⟨by linarith only [(abs_lt.mp huk_dist).1, hδ1_lo, hU1_ge],
         by linarith only [(abs_lt.mp huk_dist).2, hδ1_hi, hU1_lt]⟩
      have hukh_in : A1 / 2 ≤ ukh ∧ ukh ≤ U1max :=
        ⟨by linarith only [(abs_lt.mp hukh_dist).1, hδ1_lo, hU1_ge],
         by linarith only [(abs_lt.mp hukh_dist).2, hδ1_hi, hU1_lt]⟩
      have hK1_uk : (K1 p : ℝ) ^ uk = (k : ℝ) := by
        rw [Real.rpow_def_of_pos hK1_pos, mul_div_cancel₀ _ hlogK1_pos.ne', Real.exp_log hk_pos]
      have hK1_ukh : (K1 p : ℝ) ^ ukh = ((k + p ^ 2 : ℕ) : ℝ) := by
        rw [Real.rpow_def_of_pos hK1_pos, mul_div_cancel₀ _ hlogK1_pos.ne', Real.exp_log hkp2_pos]
      have hdens_k := (hB1 uk huk_in.1 huk_in.2).2
      have hdens_kh := (hB1 ukh hukh_in.1 hukh_in.2).1
      rw [GranvilleLumley.VolterraComparison.bandDensity_def] at hdens_k hdens_kh
      rw [hK1_uk, Nat.floor_natCast] at hdens_k
      rw [hK1_ukh, Nat.floor_natCast] at hdens_kh
      have hlip_hi : P1_hi.val uk ≤ P1_hi.val U1 + eps / 2 := by
        have h1 := P1_hi.val_lip uk U1 (by linarith only [huk_in.1, hA1_pos]) huk_in.2
          (by linarith only [hU1_ge, hA1_pos]) hU1_lt.le
        have h2 : P1_hi.lip * |uk - U1| ≤ L1 * (eps / (2 * L1)) :=
          mul_le_mul (by linarith only [le_max_right P1_lo.lip P1_hi.lip])
            (huk_dist.le.trans hδ1_lip) (abs_nonneg _) hL1_pos.le
        have h3 : L1 * (eps / (2 * L1)) = eps / 2 := by field_simp [hL1_pos.ne']
        linarith only [(abs_le.mp h1).2, h2, h3]
      have hlip_lo : P1_lo.val U1 - eps / 2 ≤ P1_lo.val ukh := by
        have h1 := P1_lo.val_lip ukh U1 (by linarith only [hukh_in.1, hA1_pos]) hukh_in.2
          (by linarith only [hU1_ge, hA1_pos]) hU1_lt.le
        have h2 : P1_lo.lip * |ukh - U1| ≤ L1 * (eps / (2 * L1)) :=
          mul_le_mul (by linarith only [le_max_left P1_lo.lip P1_hi.lip])
            (hukh_dist.le.trans hδ1_lip) (abs_nonneg _) hL1_pos.le
        have h3 : L1 * (eps / (2 * L1)) = eps / 2 := by field_simp [hL1_pos.ne']
        linarith only [(abs_le.mp h1).1, h2, h3]
      have hcnt_kh : ((k + p ^ 2 : ℕ) : ℝ) * (p1 - E1 - eps) ≤
          (GranvilleLumley.CRTInterchange.bandAvoidCount (k + p ^ 2) (K2 p) (K1 p) : ℝ) := by
        have h1 : p1 - E1 - eps ≤ (GranvilleLumley.CRTInterchange.bandAvoidCount (k + p ^ 2) (K2 p) (K1 p) : ℝ) /
            ((k + p ^ 2 : ℕ) : ℝ) := by linarith only [hdens_kh, hlip_lo, hP1_lo]
        exact le_of_eq_of_le (mul_comm _ _) ((le_div_iff₀ hkp2_pos).mp h1)
      have hcnt_k : (GranvilleLumley.CRTInterchange.bandAvoidCount k (K2 p) (K1 p) : ℝ) ≤
          (k : ℝ) * (p1 + E1 + eps) := by
        have h1 : (GranvilleLumley.CRTInterchange.bandAvoidCount k (K2 p) (K1 p) : ℝ) / (k : ℝ) ≤
            p1 + E1 + eps := by linarith only [hdens_k, hlip_hi, hP1_hi]
        exact (div_le_iff₀ hk_pos).mp h1 |>.trans_eq (mul_comm _ _)
      have h2E_nn : 0 ≤ 2 * E1 + 2 * eps := by positivity
      have hmul_k := mul_le_mul_of_nonneg_right hk_r_le h2E_nn
      have hp2_eps_nn : 0 ≤ ((p ^ 2 : ℕ) : ℝ) * eps := by positivity
      rw [Nat.cast_add] at hcnt_kh
      have hident_sub :
          (((k : ℝ) + ((p ^ 2 : ℕ) : ℝ)) * (p1 - E1 - eps) - (k : ℝ) * (p1 + E1 + eps)) -
            ((p ^ 2 : ℕ) : ℝ) * (b1_val - 4 * eps) =
          (((p ^ 2 : ℕ) : ℝ) * (2 * E1 + 2 * eps) - (k : ℝ) * (2 * E1 + 2 * eps)) +
            ((p ^ 2 : ℕ) : ℝ) * eps := by
        dsimp only [b1_val]; ring
      linarith only [hcnt_kh, hcnt_k, hident_sub, hmul_k, hp2_eps_nn]
    have hB0_lb : g0_val - 2 * eps ≤
        ((GranvilleLumley.CRTInterchange.bandAvoidCount (p ^ 2) (K1 p) p : ℝ) - (Kmin p : ℝ)) /
          ((p ^ 2 : ℕ) : ℝ) := by
      have h2_in : t1 / 2 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ U0 := ⟨by linarith only [ht1_lt1], hU0_ge⟩
      have hdens0 := (hB0 2 h2_in.1 h2_in.2).1
      rw [GranvilleLumley.VolterraComparison.bandDensity_def] at hdens0
      have hp2_eq : (p : ℝ) ^ (2 : ℝ) = ((p ^ 2 : ℕ) : ℝ) := by rw [Real.rpow_two]; norm_cast
      rw [hp2_eq, Nat.floor_natCast] at hdens0
      change P0_lo.val 2 - eps ≤
        (GranvilleLumley.CRTInterchange.bandAvoidCount (p ^ 2) (K1 p) p : ℝ) / ((p ^ 2 : ℕ) : ℝ) at hdens0
      have hKmin_r : (Kmin p : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤ eps := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (p ^ 2 : ℕ))]
        exact Nat.floor_le (by positivity)
      rw [sub_div]
      linarith only [hdens0, hKmin_r, hP0_at2]
    have hcrt := GranvilleLumley.CRTInterchange.crt_two_band_finite_lower_bound
      (p := p) (K1 := K1 p) (K2 := K2 p) (Kmin := Kmin p) (H := p ^ 2)
      (by omega) hK2_le_K1 hK1_le_p hKmin_le (by positivity)
      (mul_nonneg (by positivity) hb1_eps_pos.le) hLmin_all
    dsimp only at hcrt
    have hP0_p : ∀ q ∈ p.primesLE.filter (fun q => K1 p < q), q.Prime :=
      fun q hq => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
    have hP1_p : ∀ q ∈ (K1 p).primesLE.filter (fun q => K2 p < q), q.Prime :=
      fun q hq => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
    have hM0_eq : ((∏ q ∈ p.primesLE.filter (fun q => K1 p < q), q : ℕ) : ℝ) /
        (Nat.totient (∏ q ∈ p.primesLE.filter (fun q => K1 p < q), q) : ℝ) =
        GranvilleLumley.MertensBand.bandEulerInv (K1 p) p := by
      rw [GranvilleLumley.MertensBand.bandEulerInv_def]
      exact GranvilleLumley.CRTInterchange.div_totient_eq_prod_primes _ hP0_p
    have hM1_eq : ((∏ q ∈ (K1 p).primesLE.filter (fun q => K2 p < q), q : ℕ) : ℝ) /
        (Nat.totient (∏ q ∈ (K1 p).primesLE.filter (fun q => K2 p < q), q) : ℝ) =
        GranvilleLumley.MertensBand.bandEulerInv (K2 p) (K1 p) := by
      rw [GranvilleLumley.MertensBand.bandEulerInv_def]
      exact GranvilleLumley.CRTInterchange.div_totient_eq_prod_primes _ hP1_p
    rw [hM0_eq, hM1_eq] at hcrt
    have hLmin_div : (((p ^ 2 : ℕ) : ℝ) * (b1_val - 4 * eps)) / ((p ^ 2 : ℕ) : ℝ) = b1_val - 4 * eps :=
      mul_div_cancel_left₀ _ (by positivity : ((p ^ 2 : ℕ) : ℝ) ≠ 0)
    rw [hLmin_div] at hcrt
    have hfac_nn : 0 ≤ ((p ^ 2 : ℕ) : ℝ) / ((p ^ 2 + 1 : ℕ) : ℝ) *
        GranvilleLumley.MertensBand.bandEulerInv (K1 p) p *
        GranvilleLumley.MertensBand.bandEulerInv (K2 p) (K1 p) := by
      have he0_nn : 0 ≤ GranvilleLumley.MertensBand.bandEulerInv (K1 p) p := by
        rw [GranvilleLumley.MertensBand.bandEulerInv_def]
        exact Finset.prod_nonneg fun q hq => by
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hP0_p q hq).two_le
          exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hq2])]; linarith only [hq2])
      have he1_nn : 0 ≤ GranvilleLumley.MertensBand.bandEulerInv (K2 p) (K1 p) := by
        rw [GranvilleLumley.MertensBand.bandEulerInv_def]
        exact Finset.prod_nonneg fun q hq => by
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hP1_p q hq).two_le
          exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hq2])]; linarith only [hq2])
      positivity
    have hstep_mul :
        ((p ^ 2 : ℕ) : ℝ) / ((p ^ 2 + 1 : ℕ) : ℝ) *
          GranvilleLumley.MertensBand.bandEulerInv (K1 p) p *
          GranvilleLumley.MertensBand.bandEulerInv (K2 p) (K1 p) *
          (g0_val - 2 * eps) * (b1_val - 4 * eps) ≤
        ((p ^ 2 : ℕ) : ℝ) / ((p ^ 2 + 1 : ℕ) : ℝ) *
          GranvilleLumley.MertensBand.bandEulerInv (K1 p) p *
          GranvilleLumley.MertensBand.bandEulerInv (K2 p) (K1 p) *
          (((GranvilleLumley.CRTInterchange.bandAvoidCount (p ^ 2) (K1 p) p : ℝ) - (Kmin p : ℝ)) /
            ((p ^ 2 : ℕ) : ℝ)) *
          (b1_val - 4 * eps) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB0_lb hfac_nn) hb1_eps_pos.le
    rw [normalisedMax_eq]
    exact (hpr.trans hstep_mul).trans hcrt
  have : (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}).NeBot := atTop_inf_prime_neBot
  have hfreq : ∃ᶠ p in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}, tgt ≤ normalisedMax p :=
    (hev_lb.filter_mono inf_le_left).frequently
  have hbdd : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) normalisedMax := by
    have hfn : normalisedMax = fun p =>
        (GranvilleLumley.CRTInterchange.maxCoprimeCount
            (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2) : ℝ) /
          GranvilleLumley.CRTInterchange.meanCoprimeCount
            (GranvilleLumley.CRTInterchange.primorial p) (p ^ 2) := funext normalisedMax_eq
    rw [hfn]
    exact GranvilleLumley.SelbergUpperBound.normalisedMax_isBoundedUnder
  exact Filter.le_limsup_of_frequently_le hfreq hbdd

theorem granville_lumley_c_plus_ge :
    (54099837727421 : ℝ) / (50000000000000 : ℝ) ≤ granvilleLumleyCPlus := by
  obtain ⟨P0_lo, P0_hi, hP0_init, hP0_sub, hP0_sup, hP0_at2⟩ :=
    GranvilleLumley.VolterraBridge.band0_profile_cert
  obtain ⟨P1_lo, P1_hi, hP1_init, hP1_sub, hP1_sup, hP1_lo, hP1_hi⟩ :=
    GranvilleLumley.VolterraBridge.band1_profile_cert
  exact granville_lumley_c_plus_ge_of_profiles
    (tgt := (54099837727421 : ℝ) / (50000000000000 : ℝ))
    (t1 := 1807 / 4491) (A1 := 187 / 546) (t3 := 337909 / 2452086)
    (U0 := 8983 / 4491) (U1max := 2714 / 546) (U1 := 8982 / 1807)
    (g0_val := (526296913043848586696850 : ℝ) / (2 : ℝ) ^ 80 -
      (2 * ((25918517042 : ℝ) / (4491 * 420 * (2 : ℝ) ^ 80)) / (1807 / 4491 : ℝ) ^ 2) * 2)
    (p1 := (1638598823950491024628701782940096264650223894460509651639029134868959 : ℝ) /
      ((2 : ℝ) ^ 80 * (1807 : ℝ) ^ 14))
    (E1 := (2 * ((2627270564724 : ℝ) / (546 * 360360 * (2 : ℝ) ^ 80)) / (187 / 546 : ℝ) ^ 2) *
      (8982 / 1807 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by norm_num) (by norm_num)
    GranvilleLumley.VolterraBridge.certified_product_gt_target
    P0_lo P0_hi hP0_init hP0_sub hP0_sup hP0_at2
    P1_lo P1_hi hP1_init hP1_sub hP1_sup hP1_lo hP1_hi

end GranvilleLumley
