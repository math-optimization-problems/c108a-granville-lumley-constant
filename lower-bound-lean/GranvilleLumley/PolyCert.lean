module

public import GranvilleLumley.CertInterface
public import GranvilleLumley.PolyCertData
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

open Finset MeasureTheory GranvilleLumley.CertData

namespace GranvilleLumley

def evalList (p : List Int) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range p.length, (polyGet p j : ℝ) * u ^ j

lemma evalList_nil (u : ℝ) : evalList [] u = 0 := by simp [evalList]

lemma evalList_cons (a : Int) (ps : List Int) (u : ℝ) :
    evalList (a :: ps) u = (a : ℝ) + u * evalList ps u := by
  unfold evalList
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [polyGet, List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ']
  rw [Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

lemma evalList_continuous (p : List Int) : Continuous (evalList p) := by
  induction p with
  | nil =>
    have h : evalList [] = fun _ => (0 : ℝ) := funext evalList_nil
    rw [h]
    exact continuous_const
  | cons a ps ih =>
    have h : evalList (a :: ps) = fun u => (a : ℝ) + u * evalList ps u :=
      funext (evalList_cons a ps)
    rw [h]
    exact continuous_const.add (continuous_id.mul ih)

lemma evalList_zero (p : List Int) : evalList p 0 = (polyGet p 0 : ℝ) := by
  cases p with
  | nil => simp [evalList_nil, polyGet]
  | cons a ps => simp [evalList_cons, polyGet]

lemma polySum_eq_sum (p : List Int) :
    (polySum p : ℝ) = ∑ j ∈ Finset.range p.length, (polyGet p j : ℝ) := by
  have haux : ∀ (l : List Int) (acc : Int),
      ((l.foldl (· + ·) acc : Int) : ℝ) = (acc : ℝ) + ∑ j ∈ Finset.range l.length, (l.getD j 0 : ℝ) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a ps ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, Finset.sum_range_succ',
        List.getD_cons_zero, List.getD_cons_succ]
      rw [ih (acc + a), Int.cast_add]
      ring
  simpa [polySum, polyGet] using haux p 0

lemma evalList_one (p : List Int) : evalList p 1 = (polySum p : ℝ) := by
  rw [polySum_eq_sum, evalList]
  refine Finset.sum_congr rfl fun j _ => by simp

lemma evalList_add (p q : List Int) (u : ℝ) :
    evalList (polyAdd p q) u = evalList p u + evalList q u := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalList_nil]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, evalList_nil]
    | cons b qs =>
      simp only [polyAdd, evalList_cons, ih qs]
      push_cast
      ring

lemma evalList_scale (c : Int) (p : List Int) (u : ℝ) :
    evalList (polyScale c p) u = (c : ℝ) * evalList p u := by
  induction p with
  | nil => simp [polyScale, evalList_nil]
  | cons a ps ih =>
    simp only [polyScale, List.map_cons, evalList_cons]
    have hps : evalList (ps.map (c * ·)) u = (c : ℝ) * evalList ps u := ih
    rw [hps]
    push_cast
    ring

lemma evalList_sub (p q : List Int) (u : ℝ) :
    evalList (polySub p q) u = evalList p u - evalList q u := by
  induction p generalizing q with
  | nil =>
    simp only [polySub, evalList_nil, zero_sub]
    have hneg : q.map (- ·) = polyScale (-1) q := by
      unfold polyScale; congr 1; funext x; ring
    rw [hneg, evalList_scale]
    push_cast; ring
  | cons a ps ih =>
    cases q with
    | nil => simp [polySub, evalList_nil]
    | cons b qs =>
      simp only [polySub, evalList_cons, ih qs]
      push_cast
      ring

lemma evalList_mul (p q : List Int) (u : ℝ) :
    evalList (polyMul p q) u = evalList p u * evalList q u := by
  induction p with
  | nil => simp [polyMul, evalList_nil]
  | cons a ps ih =>
    simp only [polyMul, evalList_add, evalList_scale, evalList_cons, ih]
    push_cast
    ring

lemma polyDerivAux_length (idx : Nat) (p : List Int) :
    (polyDerivAux idx p).length = p.length := by
  induction p generalizing idx with
  | nil => rfl
  | cons a ps ih => simp [polyDerivAux, ih]

lemma polyDerivAux_getD (idx : Nat) (p : List Int) (j : Nat) :
    polyGet (polyDerivAux idx p) j = Int.ofNat (idx + j) * polyGet p j := by
  induction p generalizing idx j with
  | nil => simp [polyDerivAux, polyGet]
  | cons a ps ih =>
    cases j with
    | zero => simp [polyDerivAux, polyGet]
    | succ j' =>
      simp only [polyDerivAux, polyGet, List.getD_cons_succ]
      rw [show (polyDerivAux (idx + 1) ps).getD j' 0 = polyGet (polyDerivAux (idx + 1) ps) j' from rfl,
          ih (idx + 1) j']
      have h1 : idx + 1 + j' = idx + (j' + 1) := by omega
      rw [h1]
      rfl

lemma hasDerivAt_evalList (p : List Int) (u : ℝ) :
    HasDerivAt (evalList p) (evalList (polyDeriv p) u) u := by
  cases p with
  | nil =>
    have h : evalList [] = fun _ => (0 : ℝ) := funext evalList_nil
    rw [h, polyDeriv, evalList_nil]
    exact hasDerivAt_const u 0
  | cons a ps =>
    have h1 : evalList (a :: ps) = fun x =>
        (a : ℝ) + ∑ j ∈ Finset.range ps.length, (polyGet ps j : ℝ) * x ^ (j + 1) := by
      funext x
      rw [evalList_cons, evalList, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
    rw [h1]
    have hsum : HasDerivAt
        (fun x => ∑ j ∈ Finset.range ps.length, (polyGet ps j : ℝ) * x ^ (j + 1))
        (∑ j ∈ Finset.range ps.length, (polyGet ps j : ℝ) * (((j + 1 : ℕ) : ℝ) * u ^ j)) u :=
      HasDerivAt.fun_sum fun j _ => by
        have hp : HasDerivAt (fun x : ℝ => x ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * u ^ j) u := by
          have h := HasDerivAt.pow (hasDerivAt_id' u) (j + 1)
          change HasDerivAt (fun x : ℝ => x ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * u ^ (j + 1 - 1) * 1) u at h
          simpa using h
        exact hp.const_mul (polyGet ps j : ℝ)
    have h0 := (hasDerivAt_const u (a : ℝ)).add hsum
    have heq : (0 : ℝ) + ∑ j ∈ Finset.range ps.length, (polyGet ps j : ℝ) * (((j + 1 : ℕ) : ℝ) * u ^ j) =
        evalList (polyDeriv (a :: ps)) u := by
      rw [zero_add, polyDeriv, evalList, polyDerivAux_length]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [polyDerivAux_getD 1 ps j, Int.ofNat_eq_natCast]
      push_cast
      ring
    rwa [heq] at h0

lemma polyIntScaledAux_length (L : Int) (idx : Nat) (p : List Int) :
    (polyIntScaledAux L idx p).length = p.length := by
  induction p generalizing idx with
  | nil => rfl
  | cons a ps ih => simp [polyIntScaledAux, ih]

lemma polyIntScaledAux_getD (L : Int) (idx : Nat) (p : List Int) (j : Nat) :
    polyGet (polyIntScaledAux L idx p) j = (L / Int.ofNat (idx + j)) * polyGet p j := by
  induction p generalizing idx j with
  | nil => simp [polyIntScaledAux, polyGet]
  | cons a ps ih =>
    cases j with
    | zero => simp [polyIntScaledAux, polyGet]
    | succ j' =>
      simp only [polyIntScaledAux, polyGet, List.getD_cons_succ]
      rw [show (polyIntScaledAux L (idx + 1) ps).getD j' 0 =
            polyGet (polyIntScaledAux L (idx + 1) ps) j' from rfl,
          ih (idx + 1) j']
      have h1 : idx + 1 + j' = idx + (j' + 1) := by omega
      rw [h1]
      rfl

lemma hasDerivAt_evalList_intScaled {L : Int} (hL : (L : ℝ) ≠ 0) {p : List Int}
    (hdvd : ∀ j < p.length, Int.ofNat (j + 1) ∣ L) (u : ℝ) :
    HasDerivAt (fun x => evalList (polyIntScaled L p) x / (L : ℝ)) (evalList p u) u := by
  have hd := (hasDerivAt_evalList (polyIntScaled L p) u).div_const (L : ℝ)
  have heq : evalList (polyDeriv (polyIntScaled L p)) u / (L : ℝ) = evalList p u := by
    rw [polyIntScaled, polyDeriv]
    unfold evalList
    rw [polyDerivAux_length, polyIntScaledAux_length, div_eq_iff hL, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun j hj => ?_).symm
    have hjlt : j < p.length := Finset.mem_range.mp hj
    rw [polyDerivAux_getD 1 _ j, polyIntScaledAux_getD L 1 p j]
    have hdiv : Int.ofNat (1 + j) * (L / Int.ofNat (1 + j)) = L := by
      have h1 : 1 + j = j + 1 := by omega
      rw [h1]
      exact Int.mul_ediv_cancel' (hdvd j hjlt)
    have hcast : ((Int.ofNat (1 + j) : Int) : ℝ) * ((L / Int.ofNat (1 + j) : Int) : ℝ) = (L : ℝ) := by
      rw [← Int.cast_mul, hdiv]
    calc (polyGet p j : ℝ) * u ^ j * (L : ℝ)
        = (polyGet p j : ℝ) * u ^ j *
            (((Int.ofNat (1 + j) : Int) : ℝ) * ((L / Int.ofNat (1 + j) : Int) : ℝ)) := by
            rw [hcast]
      _ = (((Int.ofNat (1 + j) : Int) : ℝ) * (((L / Int.ofNat (1 + j) : Int) : ℝ) *
            (polyGet p j : ℝ))) * u ^ j := by
            ring
      _ = ((Int.ofNat (1 + j) * (L / Int.ofNat (1 + j) * polyGet p j) : Int) : ℝ) * u ^ j := by
            push_cast; ring
  rwa [heq] at hd

lemma integral_evalList_zero_to_u {L : Int} (hL : (L : ℝ) ≠ 0) {p : List Int}
    (hdvd : ∀ j < p.length, Int.ofNat (j + 1) ∣ L) (u : ℝ) :
    ∫ t in (0 : ℝ)..u, evalList p t = evalList (polyIntScaled L p) u / (L : ℝ) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_evalList_intScaled hL hdvd t)
    ((evalList_continuous p).intervalIntegrable 0 u)
  rw [hftc, evalList_zero]
  simp [polyIntScaled, polyGet]

lemma evalList_eq_bernstein {p : List Int} (hp : p ≠ []) (u : ℝ) :
    evalList p u =
      ∑ i ∈ Finset.range (p.length - 1 + 1),
        (bernCoeff p (p.length - 1) i : ℝ) * u ^ i * (1 - u) ^ (p.length - 1 - i) := by
  set D := p.length - 1
  have hlen : p.length = D + 1 := by
    have : 0 < p.length := List.length_pos_of_ne_nil hp
    omega
  have hbern_sum : ∀ i,
      (bernCoeff p D i : ℝ) =
        ∑ j ∈ Finset.range (i + 1), (Nat.choose (D - j) (i - j) : ℝ) * (polyGet p j : ℝ) := by
    intro i
    unfold bernCoeff
    have hfold : ∀ (l : List Nat) (acc : Int),
        ((l.foldl (fun a j => a + Int.ofNat (Nat.choose (D - j) (i - j)) * polyGet p j) acc : Int) : ℝ) =
          (acc : ℝ) + (l.map fun j => (Nat.choose (D - j) (i - j) : ℝ) * (polyGet p j : ℝ)).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        simp only [Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
        ring
    have hmap_sum : ∀ m : ℕ,
        (List.map (fun j => (Nat.choose (D - j) (i - j) : ℝ) * (polyGet p j : ℝ)) (List.range m)).sum =
          ∑ j ∈ Finset.range m, (Nat.choose (D - j) (i - j) : ℝ) * (polyGet p j : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ r ihr =>
        rw [List.range_succ, List.map_append, List.sum_append, ihr, Finset.sum_range_succ]
        simp
    rw [hfold, Int.cast_zero, zero_add, hmap_sum]
  simp_rw [hbern_sum, Finset.sum_mul]
  have hLHS : evalList p u =
      ∑ j ∈ Finset.range (D + 1), (polyGet p j : ℝ) * u ^ j * (u + (1 - u)) ^ (D - j) := by
    rw [evalList, hlen]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [hLHS]
  have hExp : ∀ j ∈ Finset.range (D + 1),
      (polyGet p j : ℝ) * u ^ j * (u + (1 - u)) ^ (D - j) =
        ∑ m ∈ Finset.range (D - j + 1),
          (Nat.choose (D - j) m : ℝ) * (polyGet p j : ℝ) * u ^ (j + m) * (1 - u) ^ (D - (j + m)) := by
    intro j _
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsub : D - j - m = D - (j + m) := by omega
    rw [hsub, pow_add]
    ring
  rw [Finset.sum_congr rfl hExp]
  trans ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
      if j ≤ i then (Nat.choose (D - j) (i - j) : ℝ) * (polyGet p j : ℝ) * u ^ i * (1 - u) ^ (D - i)
      else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ => j + m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range]
      rw [Finset.mem_range] at hm
      exact ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ heq; omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (D + 1)).filter (fun j => j ≤ i) = Finset.range (i + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]

lemma evalList_nonneg_of_allBernNonneg {p : List Int} (hp : allBernNonneg p = true)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ evalList p u := by
  by_cases hnil : p = []
  · subst hnil; simp [evalList_nil]
  · rw [evalList_eq_bernstein hnil u]
    refine Finset.sum_nonneg fun i hi => ?_
    unfold allBernNonneg at hp
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hp
    have hbi : (0 : Int) ≤ bernCoeff p (p.length - 1) i := hp i (Finset.mem_range.mp hi)
    have hbiR : (0 : ℝ) ≤ (bernCoeff p (p.length - 1) i : ℝ) := by exact_mod_cast hbi
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    positivity


noncomputable def certRFun (s : ℝ) : ℝ :=
  if s ≤ 1 then 1
  else if 9 ≤ s then 0
  else evalList (getR ⌊2 * s⌋₊) (2 * s - (⌊2 * s⌋₊ : ℝ)) / (certDenom : ℝ)

lemma certDenom_pos : (0 : ℝ) < (certDenom : ℝ) := by
  norm_num [certDenom]

lemma certL_pos : (0 : ℝ) < (certL : ℝ) := by
  norm_num [certL]

lemma certL_ne_zero : (certL : ℝ) ≠ 0 := certL_pos.ne'

lemma getR_len_le (k : Nat) (hk : k < 18) : (getR k).length ≤ 11 := by
  have hall : (List.range 18).all (fun i => decide ((getR i).length ≤ 11)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall k hk

lemma getW_len_le (m : Nat) (hm : m < 8) : (getW m).length ≤ 11 := by
  have hall : (List.range 8).all (fun i => decide ((getW i).length ≤ 11)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall m hm

lemma dvd_certL_of_lt_11 {j : Nat} (hj : j < 11) : Int.ofNat (j + 1) ∣ certL := by
  have hall : (List.range 11).all (fun i => decide (Int.ofNat (i + 1) ∣ certL)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall j hj

lemma checkRCont_true : checkRCont = true := by
  have h := checkAllR_true
  unfold checkAllR at h
  exact (Bool.and_eq_true _ _).mp h |>.1

lemma checkRPiece_true (k : Nat) (hk2 : 2 ≤ k) (hk18 : k < 18) : checkRPiece k = true := by
  have h := checkAllR_true
  unfold checkAllR at h
  have h2 := ((Bool.and_eq_true _ _).mp h).2
  simp only [List.all_eq_true, List.mem_range] at h2
  have := h2 (k - 2) (by omega)
  rwa [show k - 2 + 2 = k by omega] at this

lemma getR_knot_eq (k : Nat) (hk : k < 17) :
    polySum (getR k) = polyGet (getR (k + 1)) 0 := by
  have h := checkRCont_true
  unfold checkRCont at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.1.1.1 k hk

lemma getR_17_end : polySum (getR 17) = 0 := by
  have h := checkRCont_true
  unfold checkRCont at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

lemma evalList_getR_zero_one (k : Nat) (hk : k < 2) (u : ℝ) :
    evalList (getR k) u = (certDenom : ℝ) := by
  have h := checkRCont_true
  unfold checkRCont at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · rw [h.1.2]; simp [evalList_cons, evalList_nil]
  · rw [h.2]; simp [evalList_cons, evalList_nil]

lemma certRFun_eq_on_piece {k : Nat} (hk : k < 18) {s : ℝ}
    (hlo : (k : ℝ) / 2 ≤ s) (hhi : s ≤ ((k + 1 : Nat) : ℝ) / 2) :
    certRFun s = evalList (getR k) (2 * s - (k : ℝ)) / (certDenom : ℝ) := by
  by_cases hk2 : k < 2
  · have hs1 : s ≤ 1 := by
      have hk1 : (k + 1 : Nat) ≤ 2 := by omega
      have h1 : ((k + 1 : Nat) : ℝ) / 2 ≤ 1 := by
        have : ((k + 1 : Nat) : ℝ) ≤ 2 := by exact_mod_cast hk1
        linarith
      exact hhi.trans h1
    rw [certRFun, ite_eq_left hs1, evalList_getR_zero_one k hk2, div_self certDenom_pos.ne']
  · push Not at hk2
    have hks : (1 : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    by_cases hlt : s < ((k + 1 : Nat) : ℝ) / 2
    · by_cases hs1 : s ≤ 1
      ·
        have hs_eq : s = 1 := le_antisymm hs1 (hks.trans hlo)
        have hk_eq : k = 2 := by
          have : (k : ℝ) ≤ 2 := by linarith
          have : k ≤ 2 := by exact_mod_cast this
          omega
        subst hk_eq; subst hs_eq
        rw [certRFun, ite_eq_left le_rfl]
        have hknot := getR_knot_eq 1 (by omega)
        have h1 : evalList (getR 1) 1 = (polySum (getR 1) : ℝ) := evalList_one _
        rw [evalList_getR_zero_one 1 (by omega) 1] at h1
        have h2 : evalList (getR 2) (2 * (1 : ℝ) - (2 : Nat)) = (polyGet (getR 2) 0 : ℝ) := by
          norm_num; exact evalList_zero _
        rw [h2, ← hknot, ← h1, div_self certDenom_pos.ne']
      · have hs9 : ¬ (9 : ℝ) ≤ s := by
          have : ((k + 1 : Nat) : ℝ) ≤ 18 := by exact_mod_cast (show k + 1 ≤ 18 by omega)
          linarith
        have hfl : ⌊2 * s⌋₊ = k := by
          rw [Nat.floor_eq_iff (by linarith)]
          constructor <;> push_cast at hlt ⊢ <;> linarith
        rw [certRFun, ite_eq_right hs1, ite_eq_right hs9, hfl]
    ·
      have hs_eq : s = ((k + 1 : Nat) : ℝ) / 2 := le_antisymm hhi (le_of_not_gt hlt)
      have hu1 : 2 * s - (k : ℝ) = 1 := by rw [hs_eq]; push_cast; ring
      rw [hu1, evalList_one]
      by_cases hk17 : k = 17
      · subst hk17
        have hs9 : s = 9 := by rw [hs_eq]; norm_num
        rw [hs9, certRFun, ite_eq_right (by norm_num), ite_eq_left le_rfl, getR_17_end]
        simp
      · have hk17' : k < 17 := by omega
        have hs1 : ¬ s ≤ 1 := by
          have : (3 : ℝ) ≤ ((k + 1 : Nat) : ℝ) := by exact_mod_cast (show 3 ≤ k + 1 by omega)
          linarith
        have hs9 : ¬ (9 : ℝ) ≤ s := by
          have : ((k + 1 : Nat) : ℝ) ≤ 17 := by exact_mod_cast (show k + 1 ≤ 17 by omega)
          linarith
        have hfl : ⌊2 * s⌋₊ = k + 1 := by
          rw [hs_eq]
          have h2s : 2 * (((k + 1 : Nat) : ℝ) / 2) = ((k + 1 : Nat) : ℝ) := by ring
          rw [h2s, Nat.floor_natCast]
        rw [certRFun, ite_eq_right hs1, ite_eq_right hs9, hfl]
        have hu0 : 2 * s - ((k + 1 : Nat) : ℝ) = 0 := by rw [hs_eq]; ring
        rw [hu0, evalList_zero, getR_knot_eq k hk17']

lemma certRFun_continuousOn_piece (k : Nat) (hk : k < 18) :
    ContinuousOn certRFun (Set.Icc ((k : ℝ) / 2) (((k + 1 : Nat) : ℝ) / 2)) := by
  have hcont : ContinuousOn (fun s : ℝ => evalList (getR k) (2 * s - (k : ℝ)) / (certDenom : ℝ))
      (Set.Icc ((k : ℝ) / 2) (((k + 1 : Nat) : ℝ) / 2)) :=
    (((evalList_continuous _).comp ((continuous_const.mul continuous_id).sub continuous_const)).div_const _).continuousOn
  exact hcont.congr fun s hs => certRFun_eq_on_piece hk hs.1 hs.2

lemma certRFun_continuous : Continuous certRFun := by
  have hIcc : ∀ m : Nat, m ≤ 18 → ContinuousOn certRFun (Set.Icc (0 : ℝ) ((m : ℝ) / 2)) := by
    intro m hm
    induction m with
    | zero =>
      have : Set.Icc (0 : ℝ) ((0 : Nat) / 2 : ℝ) = {0} := by simp
      rw [this]; exact continuousOn_singleton _ _
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := certRFun_continuousOn_piece r (by omega)
      have hu : Set.Icc (0 : ℝ) (((r + 1 : Nat) : ℝ) / 2) =
          Set.Icc (0 : ℝ) ((r : ℝ) / 2) ∪ Set.Icc ((r : ℝ) / 2) (((r + 1 : Nat) : ℝ) / 2) := by
        ext x; simp only [Set.mem_Icc, Set.mem_union]
        constructor
        · intro hx
          by_cases hxr : x ≤ (r : ℝ) / 2
          · exact Or.inl ⟨hx.1, hxr⟩
          · exact Or.inr ⟨le_of_not_ge hxr, hx.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans (by push_cast; linarith)⟩
          · exact ⟨(by positivity : (0 : ℝ) ≤ (r : ℝ) / 2).trans h1, h2⟩
      rw [hu]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have h09 : ContinuousOn certRFun (Set.Icc (0 : ℝ) 9) := by
    have h18 := hIcc 18 le_rfl
    have hEq : ((18 : Nat) : ℝ) / 2 = 9 := by norm_num
    rwa [hEq] at h18
  have hle1 : ContinuousOn certRFun (Set.Iic (1 : ℝ)) :=
    continuousOn_const.congr fun s hs => by
      have hs' : s ≤ 1 := Set.mem_Iic.mp hs
      rw [certRFun, ite_eq_left hs']
  have hge9 : ContinuousOn certRFun (Set.Ici (9 : ℝ)) :=
    continuousOn_const.congr fun s hs => by
      have hs' : 9 ≤ s := Set.mem_Ici.mp hs
      rw [certRFun, ite_eq_right (by linarith), ite_eq_left hs']
  have hunion : ContinuousOn certRFun (Set.Iic (1 : ℝ) ∪ (Set.Icc (0 : ℝ) 9 ∪ Set.Ici (9 : ℝ))) :=
    hle1.union_of_isClosed (h09.union_of_isClosed hge9 isClosed_Icc isClosed_Ici)
      isClosed_Iic (isClosed_Icc.union isClosed_Ici)
  have hall : Set.Iic (1 : ℝ) ∪ (Set.Icc (0 : ℝ) 9 ∪ Set.Ici (9 : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    by_cases h1 : x ≤ 1
    · exact Or.inl h1
    · by_cases h9 : 9 ≤ x
      · exact Or.inr (Or.inr h9)
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  rw [hall, continuousOn_univ] at hunion
  exact hunion

lemma certRFun_nonneg (s : ℝ) : 0 ≤ certRFun s := by
  by_cases h1 : s ≤ 1
  · rw [certRFun, ite_eq_left h1]; norm_num
  · by_cases h9 : 9 ≤ s
    · rw [certRFun, ite_eq_right h1, ite_eq_left h9]
    · push Not at h1 h9
      set k := ⌊2 * s⌋₊
      have hk2 : 2 ≤ k := Nat.le_floor (by push_cast; linarith)
      have hk18 : k < 18 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
      have hlo : (k : ℝ) / 2 ≤ s := by
        have := Nat.floor_le (show (0 : ℝ) ≤ 2 * s by linarith)
        linarith
      have hhi : s ≤ ((k + 1 : Nat) : ℝ) / 2 := by
        have := (Nat.lt_floor_add_one (2 * s)).le
        push_cast at this ⊢; linarith
      rw [certRFun_eq_on_piece hk18 hlo hhi]
      have hp := checkRPiece_true k hk2 hk18
      unfold checkRPiece at hp
      simp only [Bool.and_eq_true] at hp
      have hnn := evalList_nonneg_of_allBernNonneg hp.1.1 (u := 2 * s - (k : ℝ))
        (by linarith) (by push_cast at hhi; linarith)
      exact div_nonneg hnn certDenom_pos.le

lemma certRFun_antitoneOn_piece (k : Nat) (hk : k < 18) :
    AntitoneOn certRFun (Set.Icc ((k : ℝ) / 2) (((k + 1 : Nat) : ℝ) / 2)) := by
  by_cases hk2 : k < 2
  · intro s hs t ht _
    rw [certRFun_eq_on_piece hk hs.1 hs.2, certRFun_eq_on_piece hk ht.1 ht.2,
        evalList_getR_zero_one k hk2, evalList_getR_zero_one k hk2]
  · push Not at hk2
    let g : ℝ → ℝ := fun s => evalList (getR k) (2 * s - (k : ℝ)) / (certDenom : ℝ)
    have hg_anti : AntitoneOn g (Set.Icc ((k : ℝ) / 2) (((k + 1 : Nat) : ℝ) / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact (((evalList_continuous _).comp
          ((continuous_const.mul continuous_id).sub continuous_const)).div_const _).continuousOn
      · intro s _
        have hd : HasDerivAt g (evalList (polyDeriv (getR k)) (2 * s - (k : ℝ)) * 2 / (certDenom : ℝ)) s := by
          have h1 : HasDerivAt (fun x : ℝ => 2 * x - (k : ℝ)) 2 s := by
            simpa using ((hasDerivAt_id s).const_mul 2).sub_const (k : ℝ)
          exact ((hasDerivAt_evalList (getR k) (2 * s - (k : ℝ))).comp s h1).div_const _
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hd : HasDerivAt g (evalList (polyDeriv (getR k)) (2 * s - (k : ℝ)) * 2 / (certDenom : ℝ)) s := by
          have h1 : HasDerivAt (fun x : ℝ => 2 * x - (k : ℝ)) 2 s := by
            simpa using ((hasDerivAt_id s).const_mul 2).sub_const (k : ℝ)
          exact ((hasDerivAt_evalList (getR k) (2 * s - (k : ℝ))).comp s h1).div_const _
        rw [hd.deriv]
        have hp := checkRPiece_true k hk2 hk
        unfold checkRPiece at hp
        simp only [Bool.and_eq_true] at hp
        have hneg := evalList_nonneg_of_allBernNonneg hp.1.2 (u := 2 * s - (k : ℝ))
          (by linarith [hs.1]) (by push_cast at hs; linarith [hs.2])
        rw [evalList_scale] at hneg
        have hle0 : evalList (polyDeriv (getR k)) (2 * s - (k : ℝ)) ≤ 0 := by
          push_cast at hneg; linarith
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) certDenom_pos.le
    intro s hs t ht hst
    rw [certRFun_eq_on_piece hk hs.1 hs.2, certRFun_eq_on_piece hk ht.1 ht.2]
    exact hg_anti hs ht hst

lemma certRFun_antitoneOn : AntitoneOn certRFun (Set.Ici 0) := by
  have hIcc : ∀ m : Nat, m ≤ 18 → AntitoneOn certRFun (Set.Icc (0 : ℝ) ((m : ℝ) / 2)) := by
    intro m hm
    induction m with
    | zero =>
      intro s hs t ht _
      have hs0 : s = 0 := le_antisymm (by simpa using hs.2) hs.1
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      rw [hs0, ht0]
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := certRFun_antitoneOn_piece r (by omega)
      intro s hs t ht hst
      by_cases ht_le : t ≤ (r : ℝ) / 2
      · exact h1 ⟨hs.1, hst.trans ht_le⟩ ⟨ht.1, ht_le⟩ hst
      · push Not at ht_le
        by_cases hs_le : s ≤ (r : ℝ) / 2
        · have ha : certRFun ((r : ℝ) / 2) ≤ certRFun s :=
            h1 ⟨hs.1, hs_le⟩ ⟨by positivity, le_rfl⟩ hs_le
          have hb : certRFun t ≤ certRFun ((r : ℝ) / 2) :=
            h2 ⟨le_rfl, by push_cast; linarith⟩ ⟨ht_le.le, ht.2⟩ ht_le.le
          exact hb.trans ha
        · exact h2 ⟨le_of_not_ge hs_le, hs.2⟩ ⟨ht_le.le, ht.2⟩ hst
  have h09 : AntitoneOn certRFun (Set.Icc (0 : ℝ) 9) := by
    have h18 := hIcc 18 le_rfl
    rwa [show ((18 : Nat) : ℝ) / 2 = 9 by norm_num] at h18
  intro s hs t ht hst
  by_cases ht9 : t ≤ 9
  · exact h09 ⟨hs, hst.trans ht9⟩ ⟨ht, ht9⟩ hst
  · have hct0 : certRFun t = 0 := by rw [certRFun, ite_eq_right (by linarith), ite_eq_left (by linarith)]
    rw [hct0]
    exact certRFun_nonneg s

lemma certRFun_lip_bound :
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |certRFun s - certRFun t| ≤ 4 * |s - t| := by
  have hderiv_le : ∀ k : Nat, k < 18 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |evalList (polyDeriv (getR k)) u * 2 / (certDenom : ℝ)| ≤ 4 := by
    have hall : (List.range 18).all (fun k =>
        let dp := polyDeriv (getR k)
        let sabs : Nat := dp.foldl (fun acc c => acc + c.natAbs) 0
        decide ((sabs : Int) ≤ 2 * certDenom)) = true := by
      decide +kernel
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
    intro k hk u hu
    have habs_le : |evalList (polyDeriv (getR k)) u| ≤
        (((polyDeriv (getR k)).foldl (fun acc c => acc + c.natAbs) 0 : Nat) : ℝ) := by
      have hfold : ∀ (l : List Int) (acc : Nat),
          ((l.foldl (fun a c => a + c.natAbs) acc : Nat) : ℝ) =
            (acc : ℝ) + ∑ j ∈ Finset.range l.length, |(l.getD j 0 : ℝ)| := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc
          simp only [List.foldl_cons, List.length_cons, Finset.sum_range_succ',
            List.getD_cons_zero, List.getD_cons_succ]
          rw [ih (acc + x.natAbs), Nat.cast_add]
          have hna : (x.natAbs : ℝ) = |(x : ℝ)| := by
            cases x with
            | ofNat n => simp
            | negSucc n =>
              rw [Int.cast_negSucc, abs_of_neg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])]
              simp only [Int.natAbs_negSucc]
              push_cast
              ring
          rw [hna]
          ring
      rw [hfold, Nat.cast_zero, zero_add, evalList]
      calc |∑ j ∈ Finset.range (polyDeriv (getR k)).length,
              (polyGet (polyDeriv (getR k)) j : ℝ) * u ^ j|
          ≤ ∑ j ∈ Finset.range (polyDeriv (getR k)).length,
              |(polyGet (polyDeriv (getR k)) j : ℝ) * u ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (polyDeriv (getR k)).length,
              |(polyGet (polyDeriv (getR k)) j : ℝ)| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_pow, abs_of_nonneg hu.1]
            have hpow1 : u ^ j ≤ 1 := pow_le_one₀ hu.1 hu.2
            exact mul_le_of_le_one_right (abs_nonneg _) hpow1
    have hbound_int : (((polyDeriv (getR k)).foldl (fun acc c => acc + c.natAbs) 0 : Nat) : ℝ) ≤
        2 * (certDenom : ℝ) := by
      have := hall k hk
      exact_mod_cast this
    rw [abs_div, abs_of_pos certDenom_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        div_le_iff₀ certDenom_pos]
    linarith
  have hpiece : ∀ k : Nat, k < 18 →
      ∀ s ∈ Set.Icc ((k : ℝ) / 2) (((k + 1 : Nat) : ℝ) / 2),
      ∀ t ∈ Set.Icc ((k : ℝ) / 2) (((k + 1 : Nat) : ℝ) / 2),
      |certRFun s - certRFun t| ≤ 4 * |s - t| := by
    intro k hk s hs t ht
    let g : ℝ → ℝ := fun x => evalList (getR k) (2 * x - (k : ℝ)) / (certDenom : ℝ)
    rw [certRFun_eq_on_piece hk hs.1 hs.2, certRFun_eq_on_piece hk ht.1 ht.2]
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g)
      (f' := fun x => evalList (polyDeriv (getR k)) (2 * x - (k : ℝ)) * 2 / (certDenom : ℝ))
      (s := Set.Icc ((k : ℝ) / 2) (((k + 1 : Nat) : ℝ) / 2))
      (C := 4)
      (fun x _ => by
        have h1 : HasDerivAt (fun y : ℝ => 2 * y - (k : ℝ)) 2 x := by
          simpa using ((hasDerivAt_id x).const_mul 2).sub_const (k : ℝ)
        exact (((hasDerivAt_evalList (getR k) (2 * x - (k : ℝ))).comp x h1).div_const _).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hderiv_le k hk (2 * x - (k : ℝ)) ⟨by linarith [hx.1], by push_cast at hx; linarith [hx.2]⟩)
      (convex_Icc _ _) ht hs
    simpa only [Real.norm_eq_abs] using hlip
  have hIcc : ∀ m : Nat, m ≤ 18 →
      ∀ s ∈ Set.Icc (0 : ℝ) ((m : ℝ) / 2),
      ∀ t ∈ Set.Icc (0 : ℝ) ((m : ℝ) / 2),
      |certRFun s - certRFun t| ≤ 4 * |s - t| := by
    intro m hm
    induction m with
    | zero =>
      intro s hs t ht
      have hs0 : s = 0 := le_antisymm (by simpa using hs.2) hs.1
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      simp [hs0, ht0]
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := hpiece r (by omega)
      intro s hs t ht
      wlog hst : s ≤ t generalizing s t
      · rw [abs_sub_comm (certRFun s), abs_sub_comm s]
        exact this t ht s hs (le_of_not_ge hst)
      by_cases ht_le : t ≤ (r : ℝ) / 2
      · exact h1 s ⟨hs.1, hst.trans ht_le⟩ t ⟨ht.1, ht_le⟩
      · push Not at ht_le
        by_cases hs_le : s ≤ (r : ℝ) / 2
        · have ha := h1 s ⟨hs.1, hs_le⟩ ((r : ℝ) / 2) ⟨by positivity, le_rfl⟩
          have hb := h2 ((r : ℝ) / 2) ⟨le_rfl, by push_cast; linarith⟩ t ⟨ht_le.le, ht.2⟩
          have htri : |certRFun s - certRFun t| ≤
              |certRFun s - certRFun ((r : ℝ) / 2)| + |certRFun ((r : ℝ) / 2) - certRFun t| :=
            abs_sub_le _ _ _
          have habs1 : |s - (r : ℝ) / 2| = (r : ℝ) / 2 - s := by
            rw [abs_of_nonpos (by linarith)]; ring
          have habs2 : |(r : ℝ) / 2 - t| = t - (r : ℝ) / 2 := by
            rw [abs_of_nonpos (by linarith)]; ring
          have habs3 : |s - t| = t - s := by
            rw [abs_of_nonpos (by linarith)]; ring
          linarith
        · exact h2 s ⟨le_of_not_ge hs_le, hs.2⟩ t ⟨ht_le.le, ht.2⟩
  have h09 : ∀ s ∈ Set.Icc (0 : ℝ) 9, ∀ t ∈ Set.Icc (0 : ℝ) 9,
      |certRFun s - certRFun t| ≤ 4 * |s - t| := by
    have h18 := hIcc 18 le_rfl
    rwa [show ((18 : Nat) : ℝ) / 2 = 9 by norm_num] at h18
  intro s t hs ht
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (certRFun s), abs_sub_comm s]
    exact this t s ht hs (le_of_not_ge hst)
  by_cases ht9 : t ≤ 9
  · exact h09 s ⟨hs, hst.trans ht9⟩ t ⟨ht, ht9⟩
  · push Not at ht9
    have hct0 : certRFun t = 0 := by rw [certRFun, ite_eq_right (by linarith), ite_eq_left ht9.le]
    by_cases hs9 : s ≤ 9
    · have h9 : certRFun 9 = 0 := by rw [certRFun, ite_eq_right (by norm_num), ite_eq_left le_rfl]
      have h1 := h09 s ⟨hs, hs9⟩ 9 ⟨by norm_num, le_rfl⟩
      rw [hct0, ← h9]
      have habs1 : |s - 9| ≤ |s - t| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      linarith
    · have hcs0 : certRFun s = 0 := by rw [certRFun, ite_eq_right (by linarith), ite_eq_left (le_of_not_ge hs9)]
      rw [hcs0, hct0, sub_self, abs_zero]
      positivity

lemma integral_certRFun_subcell {k : Nat} (hk : k < 18) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ t in ((k : ℝ) / 2 + a / 2)..((k : ℝ) / 2 + b / 2), certRFun t =
      (evalList (polyIntScaled certL (getR k)) b - evalList (polyIntScaled certL (getR k)) a) /
        (2 * (certL : ℝ) * (certDenom : ℝ)) := by
  have hcongr :
      ∫ t in ((k : ℝ) / 2 + a / 2)..((k : ℝ) / 2 + b / 2), certRFun t =
      ∫ t in ((k : ℝ) / 2 + a / 2)..((k : ℝ) / 2 + b / 2),
        evalList (getR k) (2 * t - (k : ℝ)) / (certDenom : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact certRFun_eq_on_piece hk (by linarith [ht.1]) (by push_cast; linarith [ht.2])
  rw [hcongr, intervalIntegral.integral_div]
  have hdvd : ∀ j < (getR k).length, Int.ofNat (j + 1) ∣ certL :=
    fun j hj => dvd_certL_of_lt_11 (hj.trans_le (getR_len_le k hk))
  have hsub := intervalIntegral.integral_comp_mul_sub (f := evalList (getR k))
    (a := (k : ℝ) / 2 + a / 2) (b := (k : ℝ) / 2 + b / 2) (c := (2 : ℝ)) (d := (k : ℝ))
    (by norm_num)
  have hlo : 2 * ((k : ℝ) / 2 + a / 2) - (k : ℝ) = a := by ring
  have hhi : 2 * ((k : ℝ) / 2 + b / 2) - (k : ℝ) = b := by ring
  rw [hlo, hhi] at hsub
  have hint_ab : ∫ x in a..b, evalList (getR k) x =
      (evalList (polyIntScaled certL (getR k)) b - evalList (polyIntScaled certL (getR k)) a) /
        (certL : ℝ) := by
    have h0a := integral_evalList_zero_to_u certL_ne_zero hdvd a
    have h0b := integral_evalList_zero_to_u certL_ne_zero hdvd b
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((evalList_continuous (getR k)).intervalIntegrable (μ := volume) 0 a)
      ((evalList_continuous (getR k)).intervalIntegrable (μ := volume) a b)
    rw [h0a, h0b] at hadd
    linarith [sub_div (evalList (polyIntScaled certL (getR k)) b)
      (evalList (polyIntScaled certL (getR k)) a) (certL : ℝ)]
  rw [hsub, hint_ab, smul_eq_mul]
  have hneL : (certL : ℝ) ≠ 0 := certL_ne_zero
  have hneD : (certDenom : ℝ) ≠ 0 := certDenom_pos.ne'
  field_simp

lemma certRFun_int_le (s : ℝ) (hs1 : 1 ≤ s) :
    s * certRFun s ≤ ∫ t in (s - 1)..s, certRFun t := by
  by_cases hs9 : 9 ≤ s
  · rw [certRFun, ite_eq_right (by linarith), ite_eq_left hs9, mul_zero]
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ => certRFun_nonneg t
  · push Not at hs9
    set k := ⌊2 * s⌋₊
    have hk2 : 2 ≤ k := Nat.le_floor (by push_cast; linarith)
    have hk18 : k < 18 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
    set u : ℝ := 2 * s - (k : ℝ)
    have hu0 : 0 ≤ u := by
      have := Nat.floor_le (show (0 : ℝ) ≤ 2 * s by linarith)
      linarith
    have hu1 : u ≤ 1 := by
      have := (Nat.lt_floor_add_one (2 * s)).le
      linarith
    have hs_eq : s = (k : ℝ) / 2 + u / 2 := by simp only [u]; ring
    have hs_sub1 : s - 1 = (((k - 2 : Nat) : ℝ) / 2 + u / 2) := by
      have hcast : ((k - 2 : Nat) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub hk2]; norm_num
      rw [hcast, hs_eq]; ring
    have hmid1 : ((k - 1 : Nat) : ℝ) / 2 = ((k - 2 : Nat) : ℝ) / 2 + 1 / 2 := by
      have h1 : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      have h2 : ((k - 2 : Nat) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2]; norm_num
      rw [h1, h2]; ring
    have hmid2 : (k : ℝ) / 2 = ((k - 1 : Nat) : ℝ) / 2 + 1 / 2 := by
      have h1 : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [h1]; ring
    have hc := certRFun_continuous
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (s - 1) (((k - 1 : Nat) : ℝ) / 2))
      (hc.intervalIntegrable (μ := volume) (((k - 1 : Nat) : ℝ) / 2) s)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (((k - 1 : Nat) : ℝ) / 2) ((k : ℝ) / 2))
      (hc.intervalIntegrable (μ := volume) ((k : ℝ) / 2) s)
    have hint_tot : ∫ t in (s - 1)..s, certRFun t =
        (∫ t in (((k - 2 : Nat) : ℝ) / 2 + u / 2)..(((k - 2 : Nat) : ℝ) / 2 + 1 / 2), certRFun t) +
        (∫ t in (((k - 1 : Nat) : ℝ) / 2 + 0 / 2)..(((k - 1 : Nat) : ℝ) / 2 + 1 / 2), certRFun t) +
        (∫ t in ((k : ℝ) / 2 + 0 / 2)..((k : ℝ) / 2 + u / 2), certRFun t) := by
      rw [← hsplit1, ← hsplit2]
      have h0 : ((k - 1 : Nat) : ℝ) / 2 + 0 / 2 = ((k - 1 : Nat) : ℝ) / 2 := by ring
      have h0' : (k : ℝ) / 2 + 0 / 2 = (k : ℝ) / 2 := by ring
      rw [h0, h0', ← hmid2, hs_sub1, hmid1, ← hs_eq]
      ring
    rw [hint_tot,
        integral_certRFun_subcell (by omega) hu0 hu1 le_rfl,
        integral_certRFun_subcell (by omega) le_rfl (by norm_num) le_rfl,
        integral_certRFun_subcell hk18 le_rfl hu0 hu1,
        certRFun_eq_on_piece hk18 (by linarith) (by push_cast; linarith)]
    simp only [evalList_one, evalList_zero]
    have hzero_int : ∀ p : List Int, (polyGet (polyIntScaled certL p) 0 : ℝ) = 0 := fun p => by
      simp [polyIntScaled, polyGet]
    simp only [hzero_int, sub_zero]
    have hp := checkRPiece_true k hk2 hk18
    unfold checkRPiece at hp
    simp only [Bool.and_eq_true] at hp
    have hfk := evalList_nonneg_of_allBernNonneg hp.2 hu0 hu1
    simp only [evalList_sub, evalList_add, evalList_scale, evalList_mul, evalList_cons,
      evalList_nil, mul_zero, add_zero] at hfk
    push_cast at hfk
    have hden_pos : (0 : ℝ) < 2 * (certL : ℝ) * (certDenom : ℝ) := by
      have := certL_pos; have := certDenom_pos; positivity
    rw [← add_div, ← add_div, le_div_iff₀ hden_pos]
    have hEq : s * (evalList (getR k) u / (certDenom : ℝ)) * (2 * (certL : ℝ) * (certDenom : ℝ)) =
        (certL : ℝ) * (((k : ℝ) + u) * evalList (getR k) u) := by
      rw [hs_eq]
      have hneD : (certDenom : ℝ) ≠ 0 := certDenom_pos.ne'
      field_simp
    have hu_eq : 2 * s - (k : ℝ) = u := rfl
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, mul_one] at hfk
    rw [hu_eq, hEq]
    linarith

noncomputable def certSmooth : SmoothCert where
  R := certRFun
  R_cont := certRFun_continuous
  R_nonneg := certRFun_nonneg
  R_anti := certRFun_antitoneOn
  R_le_one := fun s hs => by rw [certRFun, ite_eq_left hs.2]
  R_zero_of_ge := fun s hs => by rw [certRFun, ite_eq_right (by linarith), ite_eq_left hs]
  lipConst := 4
  lipConst_nonneg := by norm_num
  R_lip := certRFun_lip_bound
  R_int_le := certRFun_int_le


noncomputable def certWFun (v : ℝ) : ℝ :=
  if v < 1 then 0
  else if 5 ≤ v then evalList (getW 7) 1 / (certDenom : ℝ)
  else evalList (getW (⌊2 * v⌋₊ - 2)) (2 * v - (⌊2 * v⌋₊ : ℝ)) / (certDenom : ℝ)

lemma checkWCont_true : checkWCont = true := by
  have h := checkAllW_true
  unfold checkAllW at h
  exact ((Bool.and_eq_true _ _).mp h).1

lemma checkWPiece_true (m : Nat) (hm : m < 8) : checkWPiece m = true := by
  have h := checkAllW_true
  unfold checkAllW at h
  have h2 := ((Bool.and_eq_true _ _).mp h).2
  simp only [List.all_eq_true, List.mem_range] at h2
  exact h2 m hm

lemma getW_knot_eq (m : Nat) (hm : m < 7) :
    polySum (getW m) = polyGet (getW (m + 1)) 0 := by
  have h := checkWCont_true
  unfold checkWCont at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h m hm

lemma certWFun_eq_on_piece {m : Nat} (hm : m < 8) {v : ℝ}
    (hlo : ((m + 2 : Nat) : ℝ) / 2 ≤ v) (hhi : v ≤ ((m + 3 : Nat) : ℝ) / 2) :
    certWFun v = evalList (getW m) (2 * v - ((m + 2 : Nat) : ℝ)) / (certDenom : ℝ) := by
  have hv1 : ¬ v < 1 := by
    have : (2 : ℝ) ≤ ((m + 2 : Nat) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
    linarith
  by_cases hlt : v < ((m + 3 : Nat) : ℝ) / 2
  · have hv5 : ¬ (5 : ℝ) ≤ v := by
      have : ((m + 3 : Nat) : ℝ) ≤ 10 := by exact_mod_cast (show m + 3 ≤ 10 by omega)
      linarith
    have hfl : ⌊2 * v⌋₊ = m + 2 := by
      rw [Nat.floor_eq_iff (by linarith)]
      constructor <;> push_cast at hlo hlt ⊢ <;> linarith
    rw [certWFun, ite_eq_right hv1, ite_eq_right hv5, hfl]
    simp
  · have hv_eq : v = ((m + 3 : Nat) : ℝ) / 2 := le_antisymm hhi (le_of_not_gt hlt)
    have hu1 : 2 * v - ((m + 2 : Nat) : ℝ) = 1 := by rw [hv_eq]; push_cast; ring
    rw [hu1, evalList_one]
    by_cases hm7 : m = 7
    · subst hm7
      have hv5 : (5 : ℝ) ≤ v := by rw [hv_eq]; norm_num
      rw [certWFun, ite_eq_right hv1, ite_eq_left hv5, evalList_one]
    · have hm7' : m < 7 := by omega
      have hv5 : ¬ (5 : ℝ) ≤ v := by
        have : ((m + 3 : Nat) : ℝ) ≤ 9 := by exact_mod_cast (show m + 3 ≤ 9 by omega)
        linarith
      have hfl : ⌊2 * v⌋₊ = m + 3 := by
        rw [hv_eq]
        have h2v : 2 * (((m + 3 : Nat) : ℝ) / 2) = ((m + 3 : Nat) : ℝ) := by ring
        rw [h2v, Nat.floor_natCast]
      rw [certWFun, ite_eq_right hv1, ite_eq_right hv5, hfl]
      have hsub : m + 3 - 2 = m + 1 := by omega
      have hu0 : 2 * v - ((m + 3 : Nat) : ℝ) = 0 := by rw [hv_eq]; ring
      rw [hsub, hu0, evalList_zero, getW_knot_eq m hm7']

lemma certWFun_continuousOn : ContinuousOn certWFun (Set.Icc 1 5) := by
  have hpiece : ∀ m : Nat, m < 8 →
      ContinuousOn certWFun (Set.Icc (((m + 2 : Nat) : ℝ) / 2) (((m + 3 : Nat) : ℝ) / 2)) := by
    intro m hm
    have hcont : ContinuousOn (fun v : ℝ => evalList (getW m) (2 * v - ((m + 2 : Nat) : ℝ)) / (certDenom : ℝ))
        (Set.Icc (((m + 2 : Nat) : ℝ) / 2) (((m + 3 : Nat) : ℝ) / 2)) :=
      (((evalList_continuous _).comp ((continuous_const.mul continuous_id).sub continuous_const)).div_const _).continuousOn
    exact hcont.congr fun v hv => certWFun_eq_on_piece hm hv.1 hv.2
  have hIcc : ∀ r : Nat, r ≤ 8 →
      ContinuousOn certWFun (Set.Icc (1 : ℝ) (((r + 2 : Nat) : ℝ) / 2)) := by
    intro r hr
    induction r with
    | zero =>
      have : Set.Icc (1 : ℝ) (((0 + 2 : Nat) : ℝ) / 2) = {1} := by norm_num
      rw [this]; exact continuousOn_singleton _ _
    | succ q ih =>
      have h1 := ih (by omega)
      have h2 := hpiece q (by omega)
      have hu : Set.Icc (1 : ℝ) (((q + 1 + 2 : Nat) : ℝ) / 2) =
          Set.Icc (1 : ℝ) (((q + 2 : Nat) : ℝ) / 2) ∪
          Set.Icc (((q + 2 : Nat) : ℝ) / 2) (((q + 3 : Nat) : ℝ) / 2) := by
        ext x; simp only [Set.mem_Icc, Set.mem_union]
        constructor
        · intro hx
          by_cases hxq : x ≤ ((q + 2 : Nat) : ℝ) / 2
          · exact Or.inl ⟨hx.1, hxq⟩
          · exact Or.inr ⟨le_of_not_ge hxq, by push_cast at hx ⊢; linarith⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by push_cast at h2 ⊢; linarith⟩
          · have h1le : (1 : ℝ) ≤ ((q + 2 : Nat) : ℝ) / 2 := by
              have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
              push_cast; linarith
            exact ⟨h1le.trans h1, by push_cast at h2 ⊢; linarith⟩
      rw [hu]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have h8 := hIcc 8 le_rfl
  rwa [show ((8 + 2 : Nat) : ℝ) / 2 = 5 by norm_num] at h8

lemma certWFun_nonneg (v : ℝ) (hv : v ∈ Set.Icc (1 : ℝ) 5) : 0 ≤ certWFun v := by
  by_cases hv5 : v = 5
  · subst hv5
    rw [certWFun_eq_on_piece (m := 7) (by omega) (by norm_num) (by norm_num)]
    have hp := checkWPiece_true 7 (by omega)
    unfold checkWPiece at hp
    simp only [show ¬ (7 < 2) by omega, ↓reduceIte, Bool.and_eq_true] at hp
    exact div_nonneg (evalList_nonneg_of_allBernNonneg hp.1 (by norm_num) (by norm_num)) certDenom_pos.le
  · have hv5' : v < 5 := lt_of_le_of_ne hv.2 hv5
    set m := ⌊2 * v⌋₊ - 2
    have hfl2 : 2 ≤ ⌊2 * v⌋₊ := Nat.le_floor (by push_cast; linarith [hv.1])
    have hfl10 : ⌊2 * v⌋₊ < 10 := (Nat.floor_lt (by linarith [hv.1])).mpr (by push_cast; linarith)
    have hm8 : m < 8 := by omega
    have hm2 : m + 2 = ⌊2 * v⌋₊ := by omega
    have hlo : ((m + 2 : Nat) : ℝ) / 2 ≤ v := by
      rw [hm2]; linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * v by linarith [hv.1])]
    have hhi : v ≤ ((m + 3 : Nat) : ℝ) / 2 := by
      have := (Nat.lt_floor_add_one (2 * v)).le
      have hcast : ((m + 3 : Nat) : ℝ) = (⌊2 * v⌋₊ : ℝ) + 1 := by
        have : m + 3 = ⌊2 * v⌋₊ + 1 := by omega
        rw [this]; push_cast; rfl
      rw [hcast]; linarith
    rw [certWFun_eq_on_piece hm8 hlo hhi]
    have hp := checkWPiece_true m hm8
    unfold checkWPiece at hp
    have hpos : allBernNonneg (getW m) = true := by
      split_ifs at hp <;> exact ((Bool.and_eq_true _ _).mp hp).1
    exact div_nonneg (evalList_nonneg_of_allBernNonneg hpos (by linarith) (by push_cast at hhi ⊢; linarith))
      certDenom_pos.le

lemma certWFun_le_inv (v : ℝ) (hv : v ∈ Set.Icc (1 : ℝ) 2) : v * certWFun v ≤ 1 := by
  have hcell : ∀ m : Nat, m < 2 →
      ((m + 2 : Nat) : ℝ) / 2 ≤ v → v ≤ ((m + 3 : Nat) : ℝ) / 2 → v * certWFun v ≤ 1 := by
    intro m hm hlo hhi
    rw [certWFun_eq_on_piece (by omega) hlo hhi]
    set u : ℝ := 2 * v - ((m + 2 : Nat) : ℝ)
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by simp only [u]; push_cast at hhi ⊢; linarith
    have hp := checkWPiece_true m (by omega)
    unfold checkWPiece at hp
    rw [ite_eq_left hm] at hp
    have hq := evalList_nonneg_of_allBernNonneg (((Bool.and_eq_true _ _).mp hp).2) hu0 hu1
    simp only [evalList_sub, evalList_mul, evalList_cons, evalList_nil, mul_zero, add_zero,
      Int.ofNat_eq_natCast, Int.cast_natCast] at hq
    have hv_eq : 2 * v = ((m + 2 : Nat) : ℝ) + u := by simp only [u]; ring
    push_cast at hq hv_eq
    have hden := certDenom_pos
    rw [mul_div_assoc', div_le_one hden]
    nlinarith
  by_cases hv15 : v ≤ 3 / 2
  · exact hcell 0 (by omega) (by norm_num; exact hv.1) (by norm_num; exact hv15)
  · exact hcell 1 (by omega) (by norm_num; linarith) (by norm_num; exact hv.2)

lemma integral_certWFun_subcell {m : Nat} (hm : m < 8) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ r in (((m + 2 : Nat) : ℝ) / 2 + a / 2)..(((m + 2 : Nat) : ℝ) / 2 + b / 2), certWFun r =
      (evalList (polyIntScaled certL (getW m)) b - evalList (polyIntScaled certL (getW m)) a) /
        (2 * (certL : ℝ) * (certDenom : ℝ)) := by
  have hcongr :
      ∫ r in (((m + 2 : Nat) : ℝ) / 2 + a / 2)..(((m + 2 : Nat) : ℝ) / 2 + b / 2), certWFun r =
      ∫ r in (((m + 2 : Nat) : ℝ) / 2 + a / 2)..(((m + 2 : Nat) : ℝ) / 2 + b / 2),
        evalList (getW m) (2 * r - ((m + 2 : Nat) : ℝ)) / (certDenom : ℝ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le (by linarith)] at hr
    exact certWFun_eq_on_piece hm (by linarith [hr.1]) (by push_cast at hr ⊢; linarith [hr.2])
  rw [hcongr, intervalIntegral.integral_div]
  have hdvd : ∀ j < (getW m).length, Int.ofNat (j + 1) ∣ certL :=
    fun j hj => dvd_certL_of_lt_11 (hj.trans_le (getW_len_le m hm))
  have hsub := intervalIntegral.integral_comp_mul_sub (f := evalList (getW m))
    (a := ((m + 2 : Nat) : ℝ) / 2 + a / 2) (b := ((m + 2 : Nat) : ℝ) / 2 + b / 2)
    (c := (2 : ℝ)) (d := ((m + 2 : Nat) : ℝ)) (by norm_num)
  have hlo : 2 * (((m + 2 : Nat) : ℝ) / 2 + a / 2) - ((m + 2 : Nat) : ℝ) = a := by ring
  have hhi : 2 * (((m + 2 : Nat) : ℝ) / 2 + b / 2) - ((m + 2 : Nat) : ℝ) = b := by ring
  rw [hlo, hhi] at hsub
  have hint_ab : ∫ x in a..b, evalList (getW m) x =
      (evalList (polyIntScaled certL (getW m)) b - evalList (polyIntScaled certL (getW m)) a) /
        (certL : ℝ) := by
    have h0a := integral_evalList_zero_to_u certL_ne_zero hdvd a
    have h0b := integral_evalList_zero_to_u certL_ne_zero hdvd b
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((evalList_continuous (getW m)).intervalIntegrable (μ := volume) 0 a)
      ((evalList_continuous (getW m)).intervalIntegrable (μ := volume) a b)
    rw [h0a, h0b] at hadd
    linarith [sub_div (evalList (polyIntScaled certL (getW m)) b)
      (evalList (polyIntScaled certL (getW m)) a) (certL : ℝ)]
  rw [hsub, hint_ab, smul_eq_mul]
  have hneL : (certL : ℝ) ≠ 0 := certL_ne_zero
  have hneD : (certDenom : ℝ) ≠ 0 := certDenom_pos.ne'
  field_simp

lemma integral_certWFun_one_to_knot (m : Nat) (hm : m ≤ 8) :
    ∫ r in (1 : ℝ)..(((m + 2 : Nat) : ℝ) / 2), certWFun r =
      (cumWScaled m : ℝ) / (2 * (certL : ℝ) * (certDenom : ℝ)) := by
  induction m with
  | zero =>
    have h1 : ((0 + 2 : Nat) : ℝ) / 2 = 1 := by norm_num
    rw [h1, intervalIntegral.integral_same]
    simp [cumWScaled]
  | succ q ih =>
    have hprev := ih (by omega)
    have hq2_ge1 : (1 : ℝ) ≤ ((q + 2 : Nat) : ℝ) / 2 := by
      have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q; push_cast; linarith
    have hq2_le3 : ((q + 2 : Nat) : ℝ) / 2 ≤ ((q + 3 : Nat) : ℝ) / 2 := by push_cast; linarith
    have hq2_le5 : ((q + 2 : Nat) : ℝ) / 2 ≤ 5 := by
      have h : ((q + 2 : Nat) : ℝ) ≤ 10 := by exact_mod_cast (show q + 2 ≤ 10 by omega)
      linarith
    have hq3_le5 : ((q + 3 : Nat) : ℝ) / 2 ≤ 5 := by
      have h : ((q + 3 : Nat) : ℝ) ≤ 10 := by exact_mod_cast (show q + 3 ≤ 10 by omega)
      linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (1 : ℝ)) (b := ((q + 2 : Nat) : ℝ) / 2) (c := ((q + 3 : Nat) : ℝ) / 2)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hq2_ge1).mpr
        (certWFun_continuousOn.mono (Set.Icc_subset_Icc le_rfl hq2_le5)).integrableOn_Icc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hq2_le3).mpr
        (certWFun_continuousOn.mono (Set.Icc_subset_Icc hq2_ge1 hq3_le5)).integrableOn_Icc)
    have hseg := integral_certWFun_subcell (m := q) (by omega) le_rfl (by norm_num) le_rfl
    have h0 : ((q + 2 : Nat) : ℝ) / 2 + 0 / 2 = ((q + 2 : Nat) : ℝ) / 2 := by ring
    have h1 : ((q + 2 : Nat) : ℝ) / 2 + 1 / 2 = ((q + 1 + 2 : Nat) : ℝ) / 2 := by push_cast; ring
    rw [h0, h1, evalList_one, evalList_zero] at hseg
    have hz : (polyGet (polyIntScaled certL (getW q)) 0 : ℝ) = 0 := by simp [polyIntScaled, polyGet]
    rw [hz, sub_zero] at hseg
    have hcum : cumWScaled (q + 1) = cumWScaled q + polySum (polyIntScaled certL (getW q)) := by
      unfold cumWScaled
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hcum, Int.cast_add, add_div, ← hprev, ← hseg]
    have hq3 : ((q + 1 + 2 : Nat) : ℝ) / 2 = ((q + 3 : Nat) : ℝ) / 2 := by push_cast; ring
    rw [hq3] at hseg ⊢
    linarith

lemma certWFun_int_le (v : ℝ) (hv : v ∈ Set.Icc (2 : ℝ) 5) :
    v * certWFun v ≤ 1 + ∫ r in (1 : ℝ)..(v - 1), certWFun r := by
  have hcell : ∀ m : Nat, 2 ≤ m → m < 8 →
      ((m + 2 : Nat) : ℝ) / 2 ≤ v → v ≤ ((m + 3 : Nat) : ℝ) / 2 →
      v * certWFun v ≤ 1 + ∫ r in (1 : ℝ)..(v - 1), certWFun r := by
    intro m hm2 hm8 hlo hhi
    set u : ℝ := 2 * v - ((m + 2 : Nat) : ℝ)
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by simp only [u]; push_cast at hhi ⊢; linarith
    have hv_eq : v = ((m + 2 : Nat) : ℝ) / 2 + u / 2 := by simp only [u]; ring
    have hv_sub1 : v - 1 = (((m - 2 + 2 : Nat) : ℝ) / 2 + u / 2) := by
      have : ((m - 2 + 2 : Nat) : ℝ) = (m : ℝ) := by
        rw [Nat.sub_add_cancel hm2]
      rw [this, hv_eq]; push_cast; ring
    have hknot := integral_certWFun_one_to_knot (m - 2) (by omega)
    have htail := integral_certWFun_subcell (m := m - 2) (by omega) le_rfl hu0 hu1
    have h0 : ((m - 2 + 2 : Nat) : ℝ) / 2 + 0 / 2 = ((m - 2 + 2 : Nat) : ℝ) / 2 := by ring
    rw [h0, ← hv_sub1, evalList_zero] at htail
    have hz : (polyGet (polyIntScaled certL (getW (m - 2))) 0 : ℝ) = 0 := by
      simp [polyIntScaled, polyGet]
    rw [hz, sub_zero] at htail
    have hm2_ge1 : (1 : ℝ) ≤ ((m - 2 + 2 : Nat) : ℝ) / 2 := by
      have : (0 : ℝ) ≤ ((m - 2 : Nat) : ℝ) := Nat.cast_nonneg _; push_cast; linarith
    have hm2_le5 : ((m - 2 + 2 : Nat) : ℝ) / 2 ≤ 5 := by
      have h : ((m - 2 + 2 : Nat) : ℝ) ≤ 10 := by exact_mod_cast (show m - 2 + 2 ≤ 10 by omega)
      linarith
    have hm2_le_v1 : ((m - 2 + 2 : Nat) : ℝ) / 2 ≤ v - 1 := by rw [hv_sub1]; linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (1 : ℝ)) (b := ((m - 2 + 2 : Nat) : ℝ) / 2) (c := v - 1)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hm2_ge1).mpr
        (certWFun_continuousOn.mono (Set.Icc_subset_Icc le_rfl hm2_le5)).integrableOn_Icc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hm2_le_v1).mpr
        (certWFun_continuousOn.mono (Set.Icc_subset_Icc hm2_ge1 (by linarith [hv.2]))).integrableOn_Icc)
    have hint_eq : ∫ r in (1 : ℝ)..(v - 1), certWFun r =
        ((cumWScaled (m - 2) : ℝ) + evalList (polyIntScaled certL (getW (m - 2))) u) /
          (2 * (certL : ℝ) * (certDenom : ℝ)) := by
      rw [← hadd, hknot, htail, add_div]
    rw [hint_eq, certWFun_eq_on_piece hm8 hlo hhi]
    have hp := checkWPiece_true m hm8
    unfold checkWPiece at hp
    rw [ite_eq_right (by omega)] at hp
    have hgk := evalList_nonneg_of_allBernNonneg (((Bool.and_eq_true _ _).mp hp).2) hu0 hu1
    simp only [evalList_sub, evalList_add, evalList_scale, evalList_mul, evalList_cons,
      evalList_nil, mul_zero, add_zero, Int.ofNat_eq_natCast, Int.cast_natCast] at hgk
    push_cast at hgk
    have hden_pos : (0 : ℝ) < 2 * (certL : ℝ) * (certDenom : ℝ) := by
      have := certL_pos; have := certDenom_pos; positivity
    have hmul : v * (evalList (getW m) u / (certDenom : ℝ)) * (2 * (certL : ℝ) * (certDenom : ℝ)) =
        (certL : ℝ) * (((m : ℝ) + 2 + u) * evalList (getW m) u) := by
      rw [hv_eq]
      have hneD : (certDenom : ℝ) ≠ 0 := certDenom_pos.ne'
      push_cast
      field_simp
    have h1_rhs : (1 + ((cumWScaled (m - 2) : ℝ) + evalList (polyIntScaled certL (getW (m - 2))) u) /
          (2 * (certL : ℝ) * (certDenom : ℝ))) * (2 * (certL : ℝ) * (certDenom : ℝ)) =
        2 * (certL : ℝ) * (certDenom : ℝ) + (cumWScaled (m - 2) : ℝ) +
          evalList (polyIntScaled certL (getW (m - 2))) u := by
      have hneL : (certL : ℝ) ≠ 0 := certL_ne_zero
      have hneD : (certDenom : ℝ) ≠ 0 := certDenom_pos.ne'
      field_simp
      ring
    have hle_mul :
        v * (evalList (getW m) u / (certDenom : ℝ)) * (2 * (certL : ℝ) * (certDenom : ℝ)) ≤
        (1 + ((cumWScaled (m - 2) : ℝ) + evalList (polyIntScaled certL (getW (m - 2))) u) /
          (2 * (certL : ℝ) * (certDenom : ℝ))) * (2 * (certL : ℝ) * (certDenom : ℝ)) := by
      rw [hmul, h1_rhs]
      linarith
    exact le_of_mul_le_mul_right hle_mul hden_pos
  by_cases hv5 : v = 5
  · subst hv5
    exact hcell 7 (by omega) (by omega) (by norm_num) (by norm_num)
  · have hv5' : v < 5 := lt_of_le_of_ne hv.2 hv5
    set m := ⌊2 * v⌋₊ - 2
    have hfl4 : 4 ≤ ⌊2 * v⌋₊ := Nat.le_floor (by push_cast; linarith [hv.1])
    have hfl10 : ⌊2 * v⌋₊ < 10 := (Nat.floor_lt (by linarith [hv.1])).mpr (by push_cast; linarith)
    have hm2 : 2 ≤ m := by omega
    have hm8 : m < 8 := by omega
    have hm_eq : m + 2 = ⌊2 * v⌋₊ := by omega
    have hlo : ((m + 2 : Nat) : ℝ) / 2 ≤ v := by
      rw [hm_eq]; linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * v by linarith [hv.1])]
    have hhi : v ≤ ((m + 3 : Nat) : ℝ) / 2 := by
      have := (Nat.lt_floor_add_one (2 * v)).le
      have hcast : ((m + 3 : Nat) : ℝ) = (⌊2 * v⌋₊ : ℝ) + 1 := by
        have : m + 3 = ⌊2 * v⌋₊ + 1 := by omega
        rw [this]; push_cast; rfl
      rw [hcast]; linarith
    exact hcell m hm2 hm8 hlo hhi

noncomputable def certRough : RoughCert where
  W := certWFun
  W_cont := certWFun_continuousOn
  W_nonneg := certWFun_nonneg
  W_le_inv := certWFun_le_inv
  W_int_le := certWFun_int_le


@[expose] def evalRatList (p : List Rat) (u : ℝ) : ℝ :=
  p.foldr (fun c acc => (c : ℝ) + u * acc) 0

lemma evalRatList_nil (u : ℝ) : evalRatList [] u = 0 := rfl

lemma evalRatList_cons (c : Rat) (ps : List Rat) (u : ℝ) :
    evalRatList (c :: ps) u = (c : ℝ) + u * evalRatList ps u := rfl

lemma evalRatList_continuous (p : List Rat) : Continuous (evalRatList p) := by
  induction p with
  | nil =>
    have h : evalRatList [] = fun _ => (0 : ℝ) := funext evalRatList_nil
    rw [h]
    exact continuous_const
  | cons c ps ih =>
    have h : evalRatList (c :: ps) = fun u => (c : ℝ) + u * evalRatList ps u := rfl
    rw [h]
    exact continuous_const.add (continuous_id.mul ih)

lemma evalRatList_at_rat (p : List Rat) (u : Rat) :
    evalRatList p (u : ℝ) = (ratPolyEval p u : ℝ) := by
  induction p with
  | nil => simp [evalRatList_nil, ratPolyEval]
  | cons c ps ih =>
    rw [evalRatList_cons, ratPolyEval, List.foldr_cons]
    change (c : ℝ) + (u : ℝ) * evalRatList ps (u : ℝ) = ((c + u * ratPolyEval ps u : Rat) : ℝ)
    rw [ih]
    push_cast
    rfl

lemma evalRatList_toRatPoly (p : List Int) (u : ℝ) :
    evalRatList (toRatPoly p) u = evalList p u / (certDenom : ℝ) := by
  induction p with
  | nil => simp [toRatPoly, evalRatList_nil, evalList_nil]
  | cons a ps ih =>
    have hcons : toRatPoly (a :: ps) = Rat.divInt a certDenom :: toRatPoly ps := rfl
    rw [hcons, evalRatList_cons, evalList_cons, ih]
    have hdiv : ((Rat.divInt a certDenom : Rat) : ℝ) = (a : ℝ) / (certDenom : ℝ) := by
      rw [Rat.divInt_eq_div]
      push_cast
      rfl
    rw [hdiv]
    ring

lemma evalRatList_add (p q : List Rat) (u : ℝ) :
    evalRatList (ratPolyAdd p q) u = evalRatList p u + evalRatList q u := by
  induction p generalizing q with
  | nil => simp [ratPolyAdd, evalRatList_nil]
  | cons a ps ih =>
    cases q with
    | nil => simp [ratPolyAdd, evalRatList_nil]
    | cons b qs =>
      simp only [ratPolyAdd, evalRatList_cons, ih qs]
      push_cast; ring

lemma evalRatList_scale (c : Rat) (p : List Rat) (u : ℝ) :
    evalRatList (ratPolyScale c p) u = (c : ℝ) * evalRatList p u := by
  induction p with
  | nil => simp [ratPolyScale, evalRatList_nil]
  | cons a ps ih =>
    have hcons : ratPolyScale c (a :: ps) = (c * a) :: ratPolyScale c ps := rfl
    rw [hcons, evalRatList_cons, evalRatList_cons, ih]
    push_cast; ring

lemma evalRatList_mul (p q : List Rat) (u : ℝ) :
    evalRatList (ratPolyMul p q) u = evalRatList p u * evalRatList q u := by
  induction p with
  | nil => simp [ratPolyMul, evalRatList_nil]
  | cons a ps ih =>
    simp only [ratPolyMul, evalRatList_add, evalRatList_scale, evalRatList_cons, ih]
    push_cast; ring

lemma evalRatList_composeLin (p : List Rat) (a0 b0 : Rat) (t : ℝ) :
    evalRatList (ratPolyComposeLin p a0 b0) t =
      evalRatList p ((a0 : ℝ) + (b0 : ℝ) * t) := by
  have hfold : ∀ (l : List Rat) (acc pw : List Rat),
      evalRatList (l.foldl (fun (a, w) c =>
        (ratPolyAdd a (ratPolyScale c w), ratPolyMul w [a0, b0])) (acc, pw)).1 t =
      evalRatList acc t + evalRatList pw t * evalRatList l ((a0 : ℝ) + (b0 : ℝ) * t) := by
    intro l
    induction l with
    | nil => intro acc pw; simp [evalRatList_nil]
    | cons c cs ih =>
      intro acc pw
      simp only [List.foldl_cons, ih, evalRatList_add, evalRatList_scale, evalRatList_mul,
        evalRatList_cons, evalRatList_nil, mul_zero, add_zero]
      ring
  unfold ratPolyComposeLin
  rw [hfold]
  simp [evalRatList_nil, evalRatList_cons]

lemma integral_evalRatList_zero_one (p : List Rat) :
    ∫ t in (0 : ℝ)..1, evalRatList p t = (ratPolyInt01 p : ℝ) := by
  have hfold : ∀ (l : List Rat) (acc : Rat) (idx : Nat), 1 ≤ idx →
      ((l.foldl (fun (a, i) c => (a + c / i, i + 1)) (acc, (idx : Rat))).1 : ℝ) =
        (acc : ℝ) + ∫ t in (0 : ℝ)..1, t ^ (idx - 1) * evalRatList l t := by
    intro l
    induction l with
    | nil =>
      intro acc idx _
      simp [evalRatList_nil]
    | cons c cs ih =>
      intro acc idx hidx
      simp only [List.foldl_cons, evalRatList_cons]
      have hidx_cast : (idx : Rat) + 1 = ((idx + 1 : Nat) : Rat) := by push_cast; rfl
      rw [hidx_cast, ih _ (idx + 1) (by omega)]
      push_cast
      have hint_pow : ∫ t in (0 : ℝ)..1, t ^ (idx - 1) = 1 / (idx : ℝ) := by
        have hidx_ne : (idx : ℝ) ≠ 0 := by exact_mod_cast (show idx ≠ 0 by omega)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => t ^ idx / (idx : ℝ)) (f' := fun t : ℝ => t ^ (idx - 1))
          (fun t _ => by
            have h := (HasDerivAt.pow (hasDerivAt_id' t) idx).div_const (idx : ℝ)
            change HasDerivAt (fun x : ℝ => x ^ idx / (idx : ℝ))
              ((idx : ℝ) * t ^ (idx - 1) * 1 / (idx : ℝ)) t at h
            convert h using 1
            field_simp)
          ((continuous_pow (idx - 1)).intervalIntegrable (μ := volume) 0 1)
        rw [hftc, one_pow, zero_pow (by omega), zero_div, sub_zero]
      have hpow : ∫ t in (0 : ℝ)..1, t ^ (idx - 1) * ((c : ℝ) + t * evalRatList cs t) =
          (c : ℝ) / (idx : ℝ) + ∫ t in (0 : ℝ)..1, t ^ idx * evalRatList cs t := by
        have h1 : ∀ t : ℝ, t ^ (idx - 1) * ((c : ℝ) + t * evalRatList cs t) =
            (c : ℝ) * t ^ (idx - 1) + t ^ idx * evalRatList cs t := fun t => by
          have hsub : idx - 1 + 1 = idx := by omega
          calc t ^ (idx - 1) * ((c : ℝ) + t * evalRatList cs t)
              = (c : ℝ) * t ^ (idx - 1) + (t ^ (idx - 1) * t) * evalRatList cs t := by ring
            _ = (c : ℝ) * t ^ (idx - 1) + t ^ idx * evalRatList cs t := by
                rw [← pow_succ, hsub]
        simp_rw [h1]
        have hc1 : Continuous fun t : ℝ => (c : ℝ) * t ^ (idx - 1) :=
          continuous_const.mul (continuous_pow (idx - 1))
        have hc2 : Continuous fun t : ℝ => t ^ idx * evalRatList cs t :=
          (continuous_pow idx).mul (evalRatList_continuous cs)
        rw [intervalIntegral.integral_add
          (hc1.intervalIntegrable (μ := volume) 0 1)
          (hc2.intervalIntegrable (μ := volume) 0 1),
          intervalIntegral.integral_const_mul, hint_pow]
        ring
      rw [hpow]
      ring
  unfold ratPolyInt01
  have := hfold p 0 1 le_rfl
  simpa using this.symm

lemma evalRPiece_eq_certRFun {k : Nat} (hk : k < 18) {s : Rat}
    (hlo : (k : ℝ) / 2 ≤ (s : ℝ)) (hhi : (s : ℝ) ≤ ((k + 1 : Nat) : ℝ) / 2) :
    (evalRPiece k s : ℝ) = certRFun (s : ℝ) := by
  unfold evalRPiece
  rw [certRFun_eq_on_piece hk hlo hhi, ← evalRatList_toRatPoly, ← evalRatList_at_rat]
  push_cast
  rfl

lemma segIntegral_eq_integral {u th : Rat} (hth : (0 : ℝ) < (th : ℝ))
    {s : Rat × Rat × Nat × Int} (hchk : checkSegItem u th s = true) :
    ∫ v in (s.1 : ℝ)..(s.2.1 : ℝ), certRFun (((u : ℝ) - v) / (th : ℝ)) * certWFun v =
      (segIntegral u th s.1 s.2.1 s.2.2.1 s.2.2.2 : ℝ) := by
  unfold checkSegItem at hchk
  unfold segIntegral
  set va := s.1
  set vb := s.2.1
  set kw := s.2.2.1
  set kr := s.2.2.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hvab : (va : ℝ) ≤ (vb : ℝ) := by exact_mod_cast hchk.1.1.1.1
  have hkw8 : kw < 8 := hchk.1.1.1.2
  have hwlo : ((kw + 2 : Nat) : ℝ) / 2 ≤ (va : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hchk.1.1.2
    push_cast at h ⊢; exact h
  have hwhi : (vb : ℝ) ≤ ((kw + 3 : Nat) : ℝ) / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hchk.1.2
    push_cast at h ⊢; exact h
  by_cases hkr : kr < 0
  · rw [ite_eq_left hkr] at hchk ⊢
    simp only [decide_eq_true_eq] at hchk
    have h9 : (9 : ℝ) ≤ ((u : ℝ) - (vb : ℝ)) / (th : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hchk.2
      push_cast at h ⊢; exact h
    rw [Rat.cast_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => by
      rw [Set.uIcc_of_le hvab] at hv
      have hge9 : (9 : ℝ) ≤ ((u : ℝ) - v) / (th : ℝ) :=
        h9.trans (div_le_div_of_nonneg_right (by linarith [hv.2]) hth.le)
      rw [certRFun, ite_eq_right (by linarith), ite_eq_left hge9, zero_mul]]
    simp
  · rw [ite_eq_right hkr] at hchk ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hkr_nn : 0 ≤ kr := le_of_not_gt hkr
    have hkr_nat : (kr.toNat : Int) = kr := Int.toNat_of_nonneg hkr_nn
    have hkr18 : kr.toNat < 18 := by omega
    have hrlo : (kr.toNat : ℝ) / 2 ≤ ((u : ℝ) - (vb : ℝ)) / (th : ℝ) := by
      have h : (kr : ℝ) / 2 ≤ ((u : ℝ) - (vb : ℝ)) / (th : ℝ) := by
        have h' := (Rat.cast_le (K := ℝ)).mpr hchk.2.1.2
        push_cast at h' ⊢; exact h'
      rwa [← hkr_nat, Int.cast_natCast] at h
    have hrhi : ((u : ℝ) - (va : ℝ)) / (th : ℝ) ≤ ((kr.toNat + 1 : Nat) : ℝ) / 2 := by
      have h : ((u : ℝ) - (va : ℝ)) / (th : ℝ) ≤ ((kr + 1 : Int) : ℝ) / 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr hchk.2.2
        push_cast at h' ⊢; exact h'
      have hcast : ((kr + 1 : Int) : ℝ) = ((kr.toNat + 1 : Nat) : ℝ) := by
        rw [← hkr_nat]; push_cast; rfl
      rwa [hcast] at h
    by_cases hdv0 : va = vb
    · rw [hdv0, intervalIntegral.integral_same]
      simp [sub_self]
    · have hdv_pos : (0 : ℝ) < (vb : ℝ) - (va : ℝ) := sub_pos.mpr (lt_of_le_of_ne hvab (by exact_mod_cast hdv0))
      set dv := vb - va
      set aw := 2 * va - ((kw + 2 : Nat) : Rat)
      set bw := 2 * dv
      set ar := 2 * (u - va) / th - (kr : Rat)
      set br := -2 * dv / th
      have hcongr :
          ∫ v in (va : ℝ)..(vb : ℝ), certRFun (((u : ℝ) - v) / (th : ℝ)) * certWFun v =
          ∫ v in (va : ℝ)..(vb : ℝ),
            evalRatList (ratPolyMul
              (ratPolyComposeLin (toRatPoly (getW kw)) aw bw)
              (ratPolyComposeLin (toRatPoly (getR kr.toNat)) ar br))
              ((v - (va : ℝ)) / (dv : ℝ)) := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le hvab] at hv
        have hW := certWFun_eq_on_piece hkw8 (v := v) (hwlo.trans hv.1) (hv.2.trans hwhi)
        have hR := certRFun_eq_on_piece hkr18 (s := ((u : ℝ) - v) / (th : ℝ))
          (hrlo.trans (div_le_div_of_nonneg_right (by linarith [hv.2]) hth.le))
          ((div_le_div_of_nonneg_right (by linarith [hv.1]) hth.le).trans hrhi)
        rw [hR, hW, ← evalRatList_toRatPoly, ← evalRatList_toRatPoly,
            evalRatList_mul, evalRatList_composeLin, evalRatList_composeLin, mul_comm]
        have hdv_ne : (dv : ℝ) ≠ 0 := by simp only [dv]; push_cast; exact hdv_pos.ne'
        have hargW : (aw : ℝ) + (bw : ℝ) * ((v - (va : ℝ)) / (dv : ℝ)) = 2 * v - ((kw + 2 : Nat) : ℝ) := by
          simp only [aw, bw, dv]; push_cast; field_simp; ring
        have hargR : (ar : ℝ) + (br : ℝ) * ((v - (va : ℝ)) / (dv : ℝ)) =
            2 * (((u : ℝ) - v) / (th : ℝ)) - (kr.toNat : ℝ) := by
          have hkrc : (kr : ℝ) = (kr.toNat : ℝ) := by rw [← hkr_nat]; push_cast; rfl
          simp only [ar, br, dv]; push_cast; rw [hkrc]; field_simp; ring
        rw [hargW, hargR]
      rw [hcongr]
      set P := ratPolyMul
        (ratPolyComposeLin (toRatPoly (getW kw)) aw bw)
        (ratPolyComposeLin (toRatPoly (getR kr.toNat)) ar br)
      have hdv_ne : (dv : ℝ) ≠ 0 := by simp only [dv]; push_cast; exact hdv_pos.ne'
      have hchg : ∫ v in (va : ℝ)..(vb : ℝ), evalRatList P ((v - (va : ℝ)) / (dv : ℝ)) =
          (dv : ℝ) * ∫ t in (0 : ℝ)..1, evalRatList P t := by
        have h1 := intervalIntegral.integral_comp_mul_add (f := fun v => evalRatList P ((v - (va : ℝ)) / (dv : ℝ)))
          (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (dv : ℝ)) (d := (va : ℝ)) hdv_ne
        have ha0 : (dv : ℝ) * 0 + (va : ℝ) = (va : ℝ) := by ring
        have hb1 : (dv : ℝ) * 1 + (va : ℝ) = (vb : ℝ) := by simp only [dv]; push_cast; ring
        rw [ha0, hb1] at h1
        have h2 : ∫ x in (0 : ℝ)..1, evalRatList P (((dv : ℝ) * x + (va : ℝ) - (va : ℝ)) / (dv : ℝ)) =
            ∫ t in (0 : ℝ)..1, evalRatList P t := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          congr 1; field_simp; ring
        rw [h2, smul_eq_mul] at h1
        rw [h1]
        field_simp
      rw [hchg, integral_evalRatList_zero_one]
      push_cast
      rfl

lemma segChain_integral_eq {u th : Rat} (hth : (0 : ℝ) < (th : ℝ)) (hu5 : (u : ℝ) ≤ 5) :
    ∀ (segs : List (Rat × Rat × Nat × Int)) (cur : Rat),
      (1 : ℝ) ≤ (cur : ℝ) →
      checkSegChain cur u segs = true →
      segs.all (checkSegItem u th) = true →
      ∫ v in (cur : ℝ)..(u : ℝ), certRFun (((u : ℝ) - v) / (th : ℝ)) * certWFun v =
        ((segs.foldl (fun acc s => acc + segIntegral u th s.1 s.2.1 s.2.2.1 s.2.2.2) (0 : Rat) : Rat) : ℝ) := by
  intro segs
  induction segs with
  | nil =>
    intro cur _ hch _
    unfold checkSegChain at hch
    have heq : cur = u := of_decide_eq_true hch
    subst heq
    simp
  | cons s rest ih =>
    intro cur hcur1 hch hall
    unfold checkSegChain at hch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hs1 : s.1 = cur := hch.1
    have hseg := segIntegral_eq_integral hth hall.1
    have hfold_shift : ∀ (l : List (Rat × Rat × Nat × Int)) (acc : Rat),
        l.foldl (fun a x => a + segIntegral u th x.1 x.2.1 x.2.2.1 x.2.2.2) acc =
          acc + l.foldl (fun a x => a + segIntegral u th x.1 x.2.1 x.2.2.1 x.2.2.2) 0 := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x xs ihx =>
        intro acc
        simp only [List.foldl_cons, zero_add]
        rw [ihx (acc + segIntegral u th x.1 x.2.1 x.2.2.1 x.2.2.2), ihx (segIntegral u th x.1 x.2.1 x.2.2.1 x.2.2.2)]
        ring
    simp only [List.foldl_cons, zero_add]
    rw [hfold_shift rest, Rat.cast_add]
    have hs_item := hall.1
    unfold checkSegItem at hs_item
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_item
    have hvab : (s.1 : ℝ) ≤ (s.2.1 : ℝ) := by exact_mod_cast hs_item.1.1.1.1
    have hvb5 : (s.2.1 : ℝ) ≤ 5 := by
      have h1 : (s.2.1 : ℝ) ≤ ((s.2.2.1 + 3 : Nat) : ℝ) / 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr hs_item.1.2
        push_cast at h' ⊢; exact h'
      have h2 : ((s.2.2.1 + 3 : Nat) : ℝ) ≤ 10 := by exact_mod_cast (show s.2.2.1 + 3 ≤ 10 by omega)
      linarith
    have hvb1 : (1 : ℝ) ≤ (s.2.1 : ℝ) := hcur1.trans (hs1 ▸ hvab)
    have hrest := ih s.2.1 hvb1 hch.2 hall.2
    have hint_cont : ContinuousOn (fun v => certRFun (((u : ℝ) - v) / (th : ℝ)) * certWFun v) (Set.Icc 1 5) :=
      (certRFun_continuous.comp ((continuous_const.sub continuous_id).div_const _)).continuousOn.mul
        certWFun_continuousOn
    have hvb_le_u : (s.2.1 : ℝ) ≤ (u : ℝ) := by
      have hchain_le : ∀ (l : List (Rat × Rat × Nat × Int)) (c : Rat),
          checkSegChain c u l = true → l.all (checkSegItem u th) = true → c ≤ u := by
        intro l
        induction l with
        | nil => intro c hc _; exact (of_decide_eq_true hc).le
        | cons x xs ihx =>
          intro c hc ha
          unfold checkSegChain at hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [List.all_cons, Bool.and_eq_true] at ha
          have hx := ha.1
          unfold checkSegItem at hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
          exact (hc.1 ▸ hx.1.1.1.1).trans (ihx x.2.1 hc.2 ha.2)
      exact_mod_cast hchain_le rest s.2.1 hch.2 hall.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (cur : ℝ)) (b := (s.2.1 : ℝ)) (c := (u : ℝ))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (hs1 ▸ hvab)).mpr
        (hint_cont.mono (Set.Icc_subset_Icc hcur1 hvb5)).integrableOn_Icc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hvb_le_u).mpr
        (hint_cont.mono (Set.Icc_subset_Icc hvb1 hu5)).integrableOn_Icc)
    rw [← hadd, ← hs1, hseg, hrest]

theorem certBandG1_eq :
    certBandG certSmooth certRough 2 (161 / 400 : ℝ) = (certG1Rat : ℝ) := by
  unfold certBandG certSmooth certRough certG1Rat
  have hch := checkSegsG1_true
  unfold checkSegsG1 at hch
  simp only [Bool.and_eq_true] at hch
  have hth : (0 : ℝ) < (th1Rat : ℝ) := by norm_num [th1Rat]
  have hint := segChain_integral_eq hth (by norm_num) segsG1 1 (by norm_num) hch.1 hch.2
  have hR := evalRPiece_eq_certRFun (k := 9) (by omega) (s := 2 / th1Rat)
    (by norm_num [th1Rat]) (by norm_num [th1Rat])
  have hth_eq : (th1Rat : ℝ) = 161 / 400 := by norm_num [th1Rat]
  push_cast at hint hR ⊢
  rw [hth_eq] at hint hR ⊢
  rw [hR, hint]

theorem certBandG2_eq :
    certBandG certSmooth certRough (800 / 161 : ℝ) (137 / 400 : ℝ) = (certG2Rat : ℝ) := by
  unfold certBandG certSmooth certRough certG2Rat
  have hch := checkSegsG2_true
  unfold checkSegsG2 at hch
  simp only [Bool.and_eq_true] at hch
  have hth : (0 : ℝ) < (r2Rat : ℝ) := by norm_num [r2Rat]
  have hint := segChain_integral_eq hth (by norm_num [u2Rat]) segsG2 1 (by norm_num) hch.1 hch.2
  have hR0 : certRFun ((800 / 161 : ℝ) / (137 / 400 : ℝ)) = 0 := by
    rw [certRFun, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
  have hr2_eq : (r2Rat : ℝ) = 137 / 400 := by norm_num [r2Rat]
  have hu2_eq : (u2Rat : ℝ) = 800 / 161 := by norm_num [u2Rat]
  push_cast at hint ⊢
  rw [hr2_eq, hu2_eq] at hint
  rw [hr2_eq, hR0, zero_add, hint]

theorem certBandG_prod_gt_target :
    (10819963 / 10000000 : ℝ) <
      certBandG certSmooth certRough 2 (161 / 400 : ℝ) *
      certBandG certSmooth certRough (800 / 161 : ℝ) (137 / 400 : ℝ) := by
  rw [certBandG1_eq, certBandG2_eq, ← Rat.cast_mul]
  have h := checkCertProd_true
  unfold checkCertProd at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  set p := certG1Rat * certG2Rat
  have hden_pos : (0 : ℝ) < (p.den : ℝ) := by exact_mod_cast p.den_pos
  have hcast : (p : ℝ) = (p.num : ℝ) / (p.den : ℝ) := Rat.cast_def p
  rw [hcast]
  have hineq : (10819963 : ℝ) * (p.den : ℝ) < 10000000 * (p.num : ℝ) := by
    exact_mod_cast h.2
  rw [div_lt_div_iff₀ (by norm_num) hden_pos]
  linarith

end GranvilleLumley
