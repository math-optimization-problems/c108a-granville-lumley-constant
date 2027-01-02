module

public import GranvilleLumley.VolterraCore
public import GranvilleLumley.VolterraCert
public import GranvilleLumley.VolterraComparison

public section

namespace GranvilleLumley.VolterraBridge

open Finset GranvilleLumley.VolterraCore GranvilleLumley.VolterraComparison
open scoped BigOperators

noncomputable def polyEval (S : ℝ) (row : List Int) (s : ℝ) : ℝ :=
  (1 / S) * ∑ m ∈ Finset.range row.length, (row.getD m 0 : ℝ) * s ^ m

noncomputable def polyAnti (S : ℝ) (row : List Int) (s : ℝ) : ℝ :=
  (1 / S) * ∑ m ∈ Finset.range row.length, (row.getD m 0 : ℝ) * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ)

noncomputable def rowNorm (row : List Int) : ℝ :=
  ∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)|

private lemma getD_cons_succ {α : Type*} (x : α) (xs : List α) (m : ℕ) (d : α) :
    (x :: xs).getD (m + 1) d = xs.getD m d := rfl

private lemma sumIntAux_eq (xs : List Int) (acc : Int) :
    (sumIntAux xs acc : ℝ) = (acc : ℝ) + ∑ m ∈ Finset.range xs.length, (xs.getD m 0 : ℝ) := by
  induction xs generalizing acc with
  | nil => simp [sumIntAux]
  | cons x xs ih =>
    simp only [sumIntAux, List.length_cons, Finset.sum_range_succ', getD_cons_succ, List.getD_cons_zero]
    rw [ih (acc + x)]
    push_cast
    ring

private lemma polyEval_one (S : ℝ) (row : List Int) :
    polyEval S row 1 = (sumInt row : ℝ) / S := by
  unfold polyEval sumInt
  rw [sumIntAux_eq]
  simp [div_eq_mul_inv, mul_comm]

private lemma polyEval_zero (S : ℝ) (a0 : Int) (rest : List Int) :
    polyEval S (a0 :: rest) 0 = (a0 : ℝ) / S := by
  unfold polyEval
  rw [List.length_cons, Finset.sum_range_succ']
  simp [div_eq_mul_inv, mul_comm]

private lemma polyAnti_zero (S : ℝ) (row : List Int) :
    polyAnti S row 0 = 0 := by
  unfold polyAnti
  simp

private lemma getD_replicate_zero (n m : ℕ) : (List.replicate n (0 : Int)).getD m 0 = 0 := by
  by_cases h : m < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

private lemma polyEval_initRow {S : ℝ} (_hS : S ≠ 0) (D : ℕ) (S_int : Int) (s : ℝ) :
    polyEval S (initRow D S_int) s = (S_int : ℝ) / S := by
  unfold polyEval initRow
  rw [List.length_cons, List.length_replicate, Finset.sum_range_succ']
  have hzero : ∑ m ∈ Finset.range D,
      (((S_int :: List.replicate D (0 : Int)).getD (m + 1) 0 : Int) : ℝ) * s ^ (m + 1) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [getD_cons_succ, getD_replicate_zero]
    simp
  rw [hzero, zero_add, List.getD_cons_zero, pow_zero, mul_one]
  ring

private lemma polyAnti_initRow (S : ℝ) (D : ℕ) (S_int : Int) (s : ℝ) :
    polyAnti S (initRow D S_int) s = ((S_int : ℝ) / S) * s := by
  unfold polyAnti initRow
  rw [List.length_cons, List.length_replicate, Finset.sum_range_succ']
  have hzero : ∑ m ∈ Finset.range D,
      (((S_int :: List.replicate D (0 : Int)).getD (m + 1) 0 : Int) : ℝ) * s ^ (m + 1 + 1) /
        ((m + 1 + 1 : ℕ) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [getD_cons_succ, getD_replicate_zero]
    simp
  rw [hzero, zero_add, List.getD_cons_zero]
  simp [div_eq_mul_inv]; ring

private lemma polyAnti_zeroRow (S : ℝ) (n : ℕ) (s : ℝ) :
    polyAnti S (zeroRow n) s = 0 := by
  unfold polyAnti zeroRow
  have hzero : ∑ m ∈ Finset.range (List.replicate n (0 : Int)).length,
      (((List.replicate n (0 : Int)).getD m 0 : Int) : ℝ) * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [getD_replicate_zero]; simp
  rw [hzero, mul_zero]

private lemma rowNorm_nonneg (row : List Int) : 0 ≤ rowNorm row :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma polyEval_abs_le {S : ℝ} (hS : 0 < S) (row : List Int) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |polyEval S row s| ≤ rowNorm row / S := by
  unfold polyEval rowNorm
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / S), one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hS.le
  calc |∑ m ∈ Finset.range row.length, (row.getD m 0 : ℝ) * s ^ m|
      ≤ ∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ) * s ^ m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)| := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 m)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hs0 hs1)

private lemma pow_sub_eq_mul_sum (b a : ℝ) (m : ℕ) :
    b ^ m - a ^ m = (b - a) * ∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hcongr : ∑ i ∈ Finset.range m, b ^ i * a ^ (m - i) =
        a * ∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      rw [show m - i = (m - 1 - i) + 1 by omega, pow_succ]; ring
    rw [hcongr, mul_add, ← mul_assoc, mul_comm (b - a) a, mul_assoc, ← ih, pow_succ, pow_succ]
    ring

private lemma pow_sub_le_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (m : ℕ) :
    0 ≤ b ^ m - a ^ m ∧ b ^ m - a ^ m ≤ (m : ℝ) * (b - a) := by
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ ha hab m)
  · rw [pow_sub_eq_mul_sum b a m]
    have hsum : ∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i) ≤ (m : ℝ) := by
      calc ∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i)
          ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            (mul_le_mul (pow_le_one₀ (ha.trans hab) hb) (pow_le_one₀ ha (hab.trans hb))
              (pow_nonneg ha _) zero_le_one).trans_eq (mul_one 1)
        _ = (m : ℝ) := by simp
    nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ b - a)]

private lemma polyEval_lip {S : ℝ} (hS : 0 < S) (row : List Int)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |polyEval S row b - polyEval S row a| ≤ (row.length : ℝ) * (rowNorm row / S) * (b - a) := by
  unfold polyEval rowNorm
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / S)]
  have h1 : |∑ m ∈ Finset.range row.length, ((row.getD m 0 : ℝ) * b ^ m - (row.getD m 0 : ℝ) * a ^ m)| ≤
      (row.length : ℝ) * (∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)|) * (b - a) := by
    calc |∑ m ∈ Finset.range row.length, ((row.getD m 0 : ℝ) * b ^ m - (row.getD m 0 : ℝ) * a ^ m)|
        ≤ ∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ) * (b ^ m - a ^ m)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun m _ => by ring_nf
      _ ≤ ∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)| * ((row.length : ℝ) * (b - a)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_lt : (m : ℝ) ≤ (row.length : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm).le
          have hp := pow_sub_le_mul ha hab hb m
          rw [abs_mul, abs_of_nonneg hp.1]
          exact mul_le_mul_of_nonneg_left (hp.2.trans (mul_le_mul_of_nonneg_right hm_lt (by linarith)))
            (abs_nonneg _)
      _ = (row.length : ℝ) * (∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)|) * (b - a) := by
          rw [← Finset.sum_mul]; ring
  calc (1 / S) * _ ≤ (1 / S) * ((row.length : ℝ) * (∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)|) * (b - a)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (row.length : ℝ) * ((∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)|) / S) * (b - a) := by ring

private lemma polyAnti_approx_cell {S : ℝ} (hS : 0 < S) (row : List Int)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |polyAnti S row b - polyAnti S row a - (b - a) * polyEval S row a| ≤
      (row.length : ℝ) * (rowNorm row / S) * (b - a) ^ 2 := by
  unfold polyAnti polyEval rowNorm
  have heq :
      (1 / S) * (∑ m ∈ Finset.range row.length, (row.getD m 0 : ℝ) * b ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) -
      (1 / S) * (∑ m ∈ Finset.range row.length, (row.getD m 0 : ℝ) * a ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) -
      (b - a) * ((1 / S) * ∑ m ∈ Finset.range row.length, (row.getD m 0 : ℝ) * a ^ m) =
      (1 / S) * ∑ m ∈ Finset.range row.length,
        (row.getD m 0 : ℝ) * ((b ^ (m + 1) - a ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) - (b - a) * a ^ m) := by
    rw [show (b - a) * ((1 / S) * ∑ m ∈ Finset.range row.length, (row.getD m 0 : ℝ) * a ^ m) =
        (1 / S) * ∑ m ∈ Finset.range row.length, (row.getD m 0 : ℝ) * ((b - a) * a ^ m) by
      rw [← mul_assoc, mul_comm (b - a), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun _ _ => by ring]
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ => by ring
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 1 / S)]
  have hterm : ∀ m ∈ Finset.range row.length,
      |(b ^ (m + 1) - a ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) - (b - a) * a ^ m| ≤
      (row.length : ℝ) * (b - a) ^ 2 := by
    intro m hm
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hfactor : b ^ (m + 1) - a ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * ((b - a) * a ^ m) =
        (b - a) * ∑ k ∈ Finset.range (m + 1), (b ^ k * a ^ (m - k) - a ^ m) := by
      rw [pow_sub_eq_mul_sum b a (m + 1), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
      ring
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1), (b ^ k * a ^ (m - k) - a ^ m) := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : a ^ m = a ^ k * a ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [hpow]
      nlinarith [pow_le_pow_left₀ ha hab k, pow_nonneg ha (m - k)]
    have hsum_ub : ∑ k ∈ Finset.range (m + 1), (b ^ k * a ^ (m - k) - a ^ m) ≤
        ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * (b - a)) := by
      calc ∑ k ∈ Finset.range (m + 1), (b ^ k * a ^ (m - k) - a ^ m)
          ≤ ∑ _k ∈ Finset.range (m + 1), ((m : ℝ) * (b - a)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hpow : a ^ m = a ^ k * a ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
            rw [hpow, ← sub_mul]
            have hp := pow_sub_le_mul ha hab hb k
            have hk_le : (k : ℝ) ≤ m := by exact_mod_cast hkm
            calc (b ^ k - a ^ k) * a ^ (m - k)
                ≤ (b ^ k - a ^ k) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha (hab.trans hb)) hp.1
              _ = b ^ k - a ^ k := mul_one _
              _ ≤ (k : ℝ) * (b - a) := hp.2
              _ ≤ (m : ℝ) * (b - a) := mul_le_mul_of_nonneg_right hk_le (by linarith)
        _ = ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * (b - a)) := by simp
    have hdiv_eq : (b ^ (m + 1) - a ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) - (b - a) * a ^ m =
        (b ^ (m + 1) - a ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * ((b - a) * a ^ m)) / ((m + 1 : ℕ) : ℝ) := by
      field_simp [hm1_pos.ne']
    rw [hdiv_eq, hfactor, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) hsum_nn) hm1_pos.le)]
    have hm_le : (m : ℝ) ≤ (row.length : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm).le
    rw [div_le_iff₀ hm1_pos]
    calc (b - a) * ∑ k ∈ Finset.range (m + 1), (b ^ k * a ^ (m - k) - a ^ m)
        ≤ (b - a) * (((m + 1 : ℕ) : ℝ) * ((m : ℝ) * (b - a))) :=
          mul_le_mul_of_nonneg_left hsum_ub (by linarith)
      _ = (m : ℝ) * (b - a) ^ 2 * ((m + 1 : ℕ) : ℝ) := by ring
      _ ≤ (row.length : ℝ) * (b - a) ^ 2 * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)) hm1_pos.le
  have h1 : |∑ m ∈ Finset.range row.length,
        (row.getD m 0 : ℝ) * ((b ^ (m + 1) - a ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) - (b - a) * a ^ m)| ≤
      (row.length : ℝ) * (∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)|) * (b - a) ^ 2 := by
    calc _ ≤ ∑ m ∈ Finset.range row.length,
            |(row.getD m 0 : ℝ) * ((b ^ (m + 1) - a ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) - (b - a) * a ^ m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)| * ((row.length : ℝ) * (b - a) ^ 2) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hterm m hm) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  calc (1 / S) * _ ≤ (1 / S) * ((row.length : ℝ) * (∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)|) * (b - a) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (row.length : ℝ) * ((∑ m ∈ Finset.range row.length, |(row.getD m 0 : ℝ)|) / S) * (b - a) ^ 2 := by ring

private lemma rowDefWeightedAux_add (j m : ℕ) (rJ rA rK : List Int) (w : List ℕ) (acc : ℕ) :
    rowDefWeightedAux j m rJ rA rK w acc = acc + rowDefWeightedAux j m rJ rA rK w 0 := by
  induction rJ generalizing m rA rK w acc with
  | nil => simp [rowDefWeightedAux]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases rA with
      | nil => simp [rowDefWeightedAux]
      | cons ra ras =>
        cases ras with
        | nil =>
          cases rK with
          | nil => simp [rowDefWeightedAux]
          | cons rk rks =>
            cases rks with
            | nil =>
              cases w with
              | nil => simp [rowDefWeightedAux]
              | cons w0 ws =>
                cases ws with
                | nil => simp [rowDefWeightedAux]
                | cons _ _ => simp [rowDefWeightedAux]
            | cons _ _ => simp [rowDefWeightedAux]
        | cons _ _ => simp [rowDefWeightedAux]
    | cons a1 as =>
      cases rA with
      | nil => simp [rowDefWeightedAux]
      | cons ra ras =>
        cases rK with
        | nil => simp [rowDefWeightedAux]
        | cons rk rks =>
          cases w with
          | nil => simp [rowDefWeightedAux]
          | cons w0 ws =>
            simp only [rowDefWeightedAux, Nat.zero_add]
            rw [ih (m + 1) ras rks ws, ih (m + 1) ras rks ws (w0 * _), Nat.add_assoc]

private lemma rowDefWeightedAux_eq_sum (j m : ℕ) (rJ rA rK : List Int) (w : List ℕ)
    (hlenA : rA.length = rJ.length) (hlenK : rK.length = rJ.length) (hlenW : w.length = rJ.length)
    (hne : 0 < rJ.length) :
    rowDefWeightedAux j m rJ rA rK w 0 =
      (∑ i ∈ Finset.range (rJ.length - 1),
        w.getD i 0 * (Int.ofNat (j * (m + i + 1)) * rJ.getD (i + 1) 0 +
          Int.ofNat (m + i) * rJ.getD i 0 - (rK.getD i 0 - rA.getD i 0)).natAbs) +
      w.getD (rJ.length - 1) 0 *
        (Int.ofNat (m + (rJ.length - 1)) * rJ.getD (rJ.length - 1) 0 -
          (rK.getD (rJ.length - 1) 0 - rA.getD (rJ.length - 1) 0)).natAbs := by
  induction rJ generalizing m rA rK w with
  | nil => simp at hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases rA with
      | nil => simp at hlenA
      | cons ra ras =>
        have hras : ras = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenA)
        subst hras
        cases rK with
        | nil => simp at hlenK
        | cons rk rks =>
          have hrks : rks = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenK)
          subst hrks
          cases w with
          | nil => simp at hlenW
          | cons w0 ws =>
            have hws : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenW)
            subst hws
            simp [rowDefWeightedAux]
    | cons a1 as =>
      cases rA with
      | nil => simp at hlenA
      | cons ra ras =>
        cases rK with
        | nil => simp at hlenK
        | cons rk rks =>
          cases w with
          | nil => simp at hlenW
          | cons w0 ws =>
            simp only [rowDefWeightedAux, Nat.zero_add]
            rw [rowDefWeightedAux_add]
            have hih := ih (m + 1) ras rks ws
              (by simpa using hlenA) (by simpa using hlenK) (by simpa using hlenW) (by simp)
            rw [hih]
            have hlen : (a :: a1 :: as).length - 1 = as.length + 1 := by simp
            have hlen2 : (a1 :: as).length - 1 = as.length := by simp
            rw [hlen, hlen2, Finset.sum_range_succ']
            simp only [getD_cons_succ, List.getD_cons_zero]
            have hsum_congr :
                ∑ i ∈ Finset.range as.length,
                  ws.getD i 0 * (Int.ofNat (j * (m + 1 + i + 1)) * as.getD i 0 +
                    Int.ofNat (m + 1 + i) * (a1 :: as).getD i 0 - (rks.getD i 0 - ras.getD i 0)).natAbs =
                ∑ i ∈ Finset.range as.length,
                  ws.getD i 0 * (Int.ofNat (j * (m + (i + 1) + 1)) * as.getD i 0 +
                    Int.ofNat (m + (i + 1)) * (a1 :: as).getD i 0 - (rks.getD i 0 - ras.getD i 0)).natAbs := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [show m + 1 + i = m + (i + 1) by omega]
            rw [hsum_congr, show m + 1 + as.length = m + (as.length + 1) by omega,
              show m + 0 = m by omega, show m + 0 + 1 = m + 1 by omega]
            ring

private lemma cell_defect_bound {j D LD : ℕ} {S : ℝ} (hS : 0 < S) (hLD : 0 < LD)
    {rowJ rowA rowK : List Int} {w : List ℕ}
    (hJ : rowJ.length = D + 1) (hA : rowA.length = D + 1)
    (hK : rowK.length = D + 1) (hW : w.length = D + 1)
    (hw_eq : ∀ m < D + 1, (w.getD m 0 : ℝ) * ((m + 1 : ℕ) : ℝ) = (LD : ℝ))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(((j : ℝ) + s) * polyEval S rowJ s - (j : ℝ) * polyEval S rowJ 0) -
      (polyAnti S rowJ s - polyAnti S rowA s + polyAnti S rowK s)| ≤
      ((rowDefWeightedAux j 0 rowJ rowA rowK w 0 : ℕ) : ℝ) / ((LD : ℝ) * S) := by
  have hLD_r : (0 : ℝ) < LD := by exact_mod_cast hLD
  have hrowJ_ne : rowJ ≠ [] := by intro h; simp [h] at hJ
  have hpoly0 : polyEval S rowJ 0 = (1 / S) * (rowJ.getD 0 0 : ℝ) := by
    cases rowJ with
    | nil => exact absurd rfl hrowJ_ne
    | cons a0 rest => rw [polyEval_zero]; simp [div_eq_mul_inv, mul_comm]
  have hident :
      (((j : ℝ) + s) * polyEval S rowJ s - (j : ℝ) * polyEval S rowJ 0) -
        (polyAnti S rowJ s - polyAnti S rowA s + polyAnti S rowK s) =
      (1 / S) * ((∑ m ∈ Finset.range D,
        (((j * (m + 1) : ℕ) : ℝ) * (rowJ.getD (m + 1) 0 : ℝ) + (m : ℝ) * (rowJ.getD m 0 : ℝ) -
          ((rowK.getD m 0 : ℝ) - (rowA.getD m 0 : ℝ))) * (s ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) +
        ((D : ℝ) * (rowJ.getD D 0 : ℝ) - ((rowK.getD D 0 : ℝ) - (rowA.getD D 0 : ℝ))) *
          (s ^ (D + 1) / ((D + 1 : ℕ) : ℝ))) := by
    rw [hpoly0]
    unfold polyEval polyAnti
    rw [hJ, hA, hK]
    have hshift : (j : ℝ) * (∑ m ∈ Finset.range (D + 1), (rowJ.getD m 0 : ℝ) * s ^ m) -
        (j : ℝ) * (rowJ.getD 0 0 : ℝ) =
        ∑ m ∈ Finset.range D, (j : ℝ) * (rowJ.getD (m + 1) 0 : ℝ) * s ^ (m + 1) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, mul_add, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hs_mul : s * ∑ m ∈ Finset.range (D + 1), (rowJ.getD m 0 : ℝ) * s ^ m =
        ∑ m ∈ Finset.range (D + 1), (rowJ.getD m 0 : ℝ) * s ^ (m + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
    have hcomb1 :
        (((j : ℝ) + s) * ((1 / S) * ∑ m ∈ Finset.range (D + 1), (rowJ.getD m 0 : ℝ) * s ^ m) -
          (j : ℝ) * ((1 / S) * (rowJ.getD 0 0 : ℝ))) -
        ((1 / S) * ∑ m ∈ Finset.range (D + 1), (rowJ.getD m 0 : ℝ) * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ) -
          (1 / S) * ∑ m ∈ Finset.range (D + 1), (rowA.getD m 0 : ℝ) * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ) +
          (1 / S) * ∑ m ∈ Finset.range (D + 1), (rowK.getD m 0 : ℝ) * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
        (1 / S) * ((∑ m ∈ Finset.range D, (j : ℝ) * (rowJ.getD (m + 1) 0 : ℝ) * s ^ (m + 1)) +
          ∑ m ∈ Finset.range (D + 1),
            ((m : ℝ) * (rowJ.getD m 0 : ℝ) - ((rowK.getD m 0 : ℝ) - (rowA.getD m 0 : ℝ))) *
              (s ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) := by
      have hsub_all :
          (∑ m ∈ Finset.range (D + 1), (rowJ.getD m 0 : ℝ) * s ^ (m + 1)) -
          (∑ m ∈ Finset.range (D + 1), (rowJ.getD m 0 : ℝ) * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) +
          (∑ m ∈ Finset.range (D + 1), (rowA.getD m 0 : ℝ) * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) -
          (∑ m ∈ Finset.range (D + 1), (rowK.getD m 0 : ℝ) * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
          ∑ m ∈ Finset.range (D + 1),
            ((m : ℝ) * (rowJ.getD m 0 : ℝ) - ((rowK.getD m 0 : ℝ) - (rowA.getD m 0 : ℝ))) *
              (s ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hm1]; ring
      rw [← hsub_all, ← hs_mul, ← hshift]; ring
    rw [hcomb1, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hm1]; ring
  rw [hident, abs_mul, abs_of_pos (by positivity : 0 < 1 / S)]
  have haux := rowDefWeightedAux_eq_sum j 0 rowJ rowA rowK w (by omega) (by omega) (by omega) (by omega)
  rw [hJ] at haux
  simp only [Nat.add_sub_cancel, Nat.zero_add] at haux
  have haux_r : ((rowDefWeightedAux j 0 rowJ rowA rowK w 0 : ℕ) : ℝ) =
      (∑ m ∈ Finset.range D, (w.getD m 0 : ℝ) *
        |(((j * (m + 1) : ℕ) : ℝ) * (rowJ.getD (m + 1) 0 : ℝ) + (m : ℝ) * (rowJ.getD m 0 : ℝ) -
          ((rowK.getD m 0 : ℝ) - (rowA.getD m 0 : ℝ)))|) +
      (w.getD D 0 : ℝ) *
        |(D : ℝ) * (rowJ.getD D 0 : ℝ) - ((rowK.getD D 0 : ℝ) - (rowA.getD D 0 : ℝ))| := by
    have hnatAbs_r : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [haux]
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      rw [hnatAbs_r]
      simp only [Int.ofNat_eq_natCast]; push_cast; ring_nf
    · congr 1
      rw [hnatAbs_r]
      simp only [Int.ofNat_eq_natCast]; push_cast; ring_nf
  have hinv_m : ∀ m < D + 1, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) = (w.getD m 0 : ℝ) / (LD : ℝ) := fun m hm => by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hwe := hw_eq m hm
    field_simp [hm1, hLD_r.ne']; linarith
  have hbound_inner :
      |(∑ m ∈ Finset.range D,
        (((j * (m + 1) : ℕ) : ℝ) * (rowJ.getD (m + 1) 0 : ℝ) + (m : ℝ) * (rowJ.getD m 0 : ℝ) -
          ((rowK.getD m 0 : ℝ) - (rowA.getD m 0 : ℝ))) * (s ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) +
        ((D : ℝ) * (rowJ.getD D 0 : ℝ) - ((rowK.getD D 0 : ℝ) - (rowA.getD D 0 : ℝ))) *
          (s ^ (D + 1) / ((D + 1 : ℕ) : ℝ))| ≤
      ((rowDefWeightedAux j 0 rowJ rowA rowK w 0 : ℕ) : ℝ) / (LD : ℝ) := by
    rw [haux_r, add_div, Finset.sum_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      have hm_lt : m < D + 1 := Nat.lt_succ_of_lt (Finset.mem_range.mp hm)
      rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hs0 _) (by positivity))]
      have hs_le : s ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ (w.getD m 0 : ℝ) / (LD : ℝ) := by
        rw [← hinv_m m hm_lt]
        exact div_le_div_of_nonneg_right (pow_le_one₀ hs0 hs1) (by positivity)
      calc _ ≤ |_| * ((w.getD m 0 : ℝ) / (LD : ℝ)) := mul_le_mul_of_nonneg_left hs_le (abs_nonneg _)
        _ = (w.getD m 0 : ℝ) * |_| / (LD : ℝ) := by ring
    · rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hs0 _) (by positivity))]
      have hs_le : s ^ (D + 1) / ((D + 1 : ℕ) : ℝ) ≤ (w.getD D 0 : ℝ) / (LD : ℝ) := by
        rw [← hinv_m D (Nat.lt_succ_self D)]
        exact div_le_div_of_nonneg_right (pow_le_one₀ hs0 hs1) (by positivity)
      calc _ ≤ |_| * ((w.getD D 0 : ℝ) / (LD : ℝ)) := mul_le_mul_of_nonneg_left hs_le (abs_nonneg _)
        _ = (w.getD D 0 : ℝ) * |_| / (LD : ℝ) := by ring
  calc (1 / S) * _ ≤ (1 / S) * (((rowDefWeightedAux j 0 rowJ rowA rowK w 0 : ℕ) : ℝ) / (LD : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound_inner (by positivity)
    _ = ((rowDefWeightedAux j 0 rowJ rowA rowK w 0 : ℕ) : ℝ) / ((LD : ℝ) * S) := by ring

private lemma evalPolyScaledAux_eq (tauNum tauDen : ℕ) (xs : List Int) (acc : Int) (powDen : ℕ) :
    (evalPolyScaledAux tauNum tauDen xs acc powDen : ℝ) =
      (acc : ℝ) * (tauNum : ℝ) ^ xs.length +
      (powDen : ℝ) * (tauDen : ℝ) *
        ∑ m ∈ Finset.range xs.length,
          (xs.getD m 0 : ℝ) * (tauDen : ℝ) ^ m * (tauNum : ℝ) ^ (xs.length - 1 - m) := by
  induction xs generalizing acc powDen with
  | nil => simp [evalPolyScaledAux]
  | cons c cs ih =>
    simp only [evalPolyScaledAux, List.length_cons]
    rw [ih, Finset.sum_range_succ']
    simp only [getD_cons_succ, List.getD_cons_zero, Nat.add_sub_cancel, Nat.sub_zero, pow_zero,
      mul_one, Int.ofNat_eq_natCast]
    push_cast
    have hpow : (tauNum : ℝ) ^ (cs.length + 1) = (tauNum : ℝ) * (tauNum : ℝ) ^ cs.length := by
      rw [pow_succ]; ring
    rw [hpow]
    have hsum :
        ((powDen : ℝ) * (tauDen : ℝ)) * (tauDen : ℝ) *
          ∑ m ∈ Finset.range cs.length,
            (cs.getD m 0 : ℝ) * (tauDen : ℝ) ^ m * (tauNum : ℝ) ^ (cs.length - 1 - m) =
        (powDen : ℝ) * (tauDen : ℝ) *
          ∑ m ∈ Finset.range cs.length,
            (cs.getD m 0 : ℝ) * (tauDen : ℝ) ^ (m + 1) * (tauNum : ℝ) ^ (cs.length - (m + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show cs.length - (m + 1) = cs.length - 1 - m by omega, pow_succ]; ring
    rw [hsum]; ring

lemma evalPolyScaled_eq {S : ℝ} (hS : 0 < S) {row : List Int} {D tauNum tauDen : ℕ}
    (hlen : row.length = D + 1) (htauD : 0 < tauDen) :
    ((evalPolyScaled row tauNum tauDen : Int) : ℝ) / (S * (tauDen : ℝ) ^ D) =
      polyEval S row ((tauNum : ℝ) / (tauDen : ℝ)) := by
  have htD_pos : (0 : ℝ) < tauDen := by exact_mod_cast htauD
  cases hrev : row.reverse with
  | nil =>
    have := List.length_reverse (as := row)
    rw [hrev, hlen] at this; simp at this
  | cons cD rest =>
    have hrest_len : rest.length = D := by
      have := List.length_reverse (as := row)
      rw [hrev, hlen, List.length_cons] at this; omega
    unfold evalPolyScaled
    rw [hrev, evalPolyScaledAux_eq, hrest_len]
    have hrev_get : ∀ i < D + 1, row.reverse.getD i 0 = row.getD (D - i) 0 := by
      intro i hi
      have h1 : row.reverse.getD i 0 = (row.reverse[i]'(by rw [List.length_reverse, hlen]; omega)) := by
        simp [List.getD_eq_getElem?_getD, List.length_reverse, hlen, hi]
      have h2 : row.getD (D - i) 0 = (row[D - i]'(by rw [hlen]; omega)) := by
        simp [List.getD_eq_getElem?_getD, hlen, show D - i < D + 1 by omega]
      rw [h1, h2, List.getElem_reverse]
      congr 1; omega
    have hcD : cD = row.getD D 0 := by
      have := hrev_get 0 (by omega)
      rw [hrev, List.getD_cons_zero, Nat.sub_zero] at this
      exact this
    have hrest_get : ∀ m < D, rest.getD m 0 = row.getD (D - 1 - m) 0 := by
      intro m hm
      have := hrev_get (m + 1) (by omega)
      rw [hrev, getD_cons_succ] at this
      rw [this]; congr 1; omega
    have hsum_flip :
        (1 : ℝ) * (tauDen : ℝ) *
          ∑ m ∈ Finset.range D, (rest.getD m 0 : ℝ) * (tauDen : ℝ) ^ m * (tauNum : ℝ) ^ (D - 1 - m) =
        ∑ k ∈ Finset.range D, (row.getD k 0 : ℝ) * (tauNum : ℝ) ^ k * (tauDen : ℝ) ^ (D - k) := by
      rw [one_mul, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => D - 1 - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_range] at hm₁ hm₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        refine ⟨D - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm
        have hmD : m < D := Finset.mem_range.mp hm
        rw [hrest_get m hmD, show D - (D - 1 - m) = m + 1 by omega, pow_succ]
        ring
    rw [Nat.cast_one, hsum_flip, hcD]
    unfold polyEval
    rw [hlen, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hdiv_all :
        ((row.getD D 0 : ℝ) * (tauNum : ℝ) ^ D +
          ∑ k ∈ Finset.range D, (row.getD k 0 : ℝ) * (tauNum : ℝ) ^ k * (tauDen : ℝ) ^ (D - k)) /
          (S * (tauDen : ℝ) ^ D) =
        (1 / S) * ((row.getD D 0 : ℝ) * ((tauNum : ℝ) / (tauDen : ℝ)) ^ D) +
          ∑ k ∈ Finset.range D, (1 / S) * ((row.getD k 0 : ℝ) * ((tauNum : ℝ) / (tauDen : ℝ)) ^ k) := by
      rw [add_div, Finset.sum_div]
      congr 1
      · rw [div_pow]; field_simp [hS.ne', (pow_pos htD_pos D).ne']
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkD : k ≤ D := (Finset.mem_range.mp hk).le
        rw [div_pow]
        have hpow_split : (tauDen : ℝ) ^ D = (tauDen : ℝ) ^ k * (tauDen : ℝ) ^ (D - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkD]
        rw [hpow_split]
        field_simp [hS.ne', (pow_pos htD_pos k).ne', (pow_pos htD_pos (D - k)).ne']
    rw [hdiv_all, add_comm]

private lemma checkActiveLoop_spec (w : List ℕ) (j : ℕ) (prev : List Int)
    (cur lagA lagK : List (List Int)) (acc cumDef : ℕ) (lastRow : List Int)
    (hok : checkActiveLoop w j prev cur lagA lagK acc = some (cumDef, lastRow)) :
    (cur.length ≤ lagA.length ∧ cur.length ≤ lagK.length) ∧
    (cur = [] → lastRow = prev ∧ cumDef = acc) ∧
    (0 < cur.length → lastRow = cur.getD (cur.length - 1) []) ∧
    (∀ i < cur.length, (cur.getD i []).length = w.length) ∧
    (∀ i < cur.length, (cur.getD i []).getD 0 0 =
      sumInt (if i = 0 then prev else cur.getD (i - 1) [])) ∧
    (acc + ∑ i ∈ Finset.range cur.length,
      rowDefWeightedAux (j + i) 0 (cur.getD i []) (lagA.getD i []) (lagK.getD i []) w 0 = cumDef) := by
  induction cur generalizing j prev lagA lagK acc with
  | nil =>
    simp only [checkActiveLoop, Option.some.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    simp
  | cons rowJ restCur ih =>
    cases lagA with
    | nil => simp [checkActiveLoop] at hok
    | cons rowA restA =>
      cases lagK with
      | nil => simp [checkActiveLoop] at hok
      | cons rowK restK =>
        simp only [checkActiveLoop] at hok
        split at hok
        · simp at hok
        · rename_i hlen_dec
          have hlenJ : rowJ.length = w.length := of_decide_eq_true hlen_dec
          cases rowJ with
          | nil => simp at hok
          | cons a0 rowRest =>
            dsimp only at hok
            split at hok
            · simp at hok
            · rename_i ha0_dec
              have ha0 : a0 = sumInt prev := of_decide_eq_true ha0_dec
              have hsub := ih (j + 1) (a0 :: rowRest) restA restK
                (rowDefWeightedAux j 0 (a0 :: rowRest) rowA rowK w acc) hok
              obtain ⟨⟨hLA, hLK⟩, hemp, hlast, hlen_r, hcont_r, hdef_r⟩ := hsub
              refine ⟨⟨by simpa using Nat.succ_le_succ hLA, by simpa using Nat.succ_le_succ hLK⟩,
                by intro h; simp at h, ?_, ?_, ?_, ?_⟩
              · intro _
                cases restCur with
                | nil =>
                  have := hemp rfl
                  simpa using this.1
                | cons r1 rs =>
                  have := hlast (by simp)
                  simpa using this
              · intro i hi
                cases i with
                | zero => simpa using hlenJ
                | succ i' => exact hlen_r i' (by simpa using hi)
              · intro i hi
                cases i with
                | zero => simpa using ha0
                | succ i' =>
                  have h1 := hcont_r i' (by simpa using hi)
                  cases i' with
                  | zero => simpa using h1
                  | succ i'' => simpa using h1
              · rw [List.length_cons, Finset.sum_range_succ']
                simp only [getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
                rw [rowDefWeightedAux_add] at hdef_r
                have hcongr :
                    ∑ i ∈ Finset.range restCur.length,
                      rowDefWeightedAux (j + (i + 1)) 0 (restCur.getD i []) (restA.getD i []) (restK.getD i []) w 0 =
                    ∑ i ∈ Finset.range restCur.length,
                      rowDefWeightedAux (j + 1 + i) 0 (restCur.getD i []) (restA.getD i []) (restK.getD i []) w 0 := by
                  refine Finset.sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by omega]
                rw [hcongr]
                omega

theorem verifyActive_sound {aNum aDen M D LD : ℕ} {S_int : Int} {w : List ℕ}
    {active : List (List Int)} {cumDef : ℕ} {lastRow : List Int}
    (ha0 : 0 < aNum) (haK : aNum < aDen) (hKM : aDen < M) (hLD : 0 < LD)
    (hS : (0 : ℝ) < (S_int : ℝ))
    (hW : w.length = D + 1)
    (hw_eq : ∀ m < D + 1, (w.getD m 0 : ℝ) * ((m + 1 : ℕ) : ℝ) = (LD : ℝ))
    (hok : verifyActive aNum aDen M D S_int w active = some (cumDef, lastRow)) :
    let K : ℝ := (aDen : ℝ)
    let A : ℝ := (aNum : ℝ) / K
    let Umax : ℝ := (M : ℝ) / K
    let S : ℝ := (S_int : ℝ)
    ∃ P : VolterraProfile A Umax,
      (∀ u, 0 ≤ u → u ≤ A → P.val u = 1) ∧
      (∀ u, A ≤ u → u ≤ Umax →
        |u * P.val u - bandOp A P.anti u| ≤ (cumDef : ℝ) / (K * (LD : ℝ) * S)) ∧
      lastRow.length = D + 1 ∧
      (∀ s, 0 ≤ s → s ≤ 1 → P.val (((M - 1 : ℕ) + s) / K) = polyEval S lastRow s) := by
  intro K A Umax S
  unfold verifyActive at hok
  split at hok
  · simp at hok
  · rename_i hlen_dec
    have hact_len : active.length + aNum = M := of_decide_eq_true hlen_dec
    have hact_pos : 0 < active.length := by omega
    obtain ⟨_, _, hlast_eq, hlen_act, hcont_act, hdef_sum⟩ :=
      checkActiveLoop_spec w aNum (initRow D S_int) active
        (mkFullTable aNum D S_int active)
        (List.replicate (aDen - aNum) (zeroRow (D + 1)) ++ mkFullTable aNum D S_int active)
        0 cumDef lastRow hok
    rw [Nat.zero_add] at hdef_sum
    let tbl := mkFullTable aNum D S_int active
    have htbl_len : tbl.length = M := by
      simp only [tbl, mkFullTable, List.length_append, List.length_replicate]; omega
    have htbl_init : ∀ i < aNum, tbl.getD i [] = initRow D S_int := by
      intro i hi
      simp [tbl, mkFullTable, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
    have htbl_act : ∀ i < active.length, tbl.getD (aNum + i) [] = active.getD i [] := by
      intro i hi
      have h1 : (List.replicate aNum (initRow D S_int)).length = aNum := List.length_replicate
      simp only [tbl, mkFullTable, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), h1, Nat.add_sub_cancel_left]
    have htbl_rowlen : ∀ i < M, (tbl.getD i []).length = D + 1 := by
      intro i hi
      by_cases h : i < aNum
      · rw [htbl_init i h]; simp [initRow]
      · have hi' : i - aNum < active.length := by omega
        have heq : tbl.getD i [] = active.getD (i - aNum) [] := by
          rw [← htbl_act (i - aNum) hi', show aNum + (i - aNum) = i by omega]
        rw [heq, hlen_act (i - aNum) hi', hW]
    have htbl_cont : ∀ i, i + 1 < M →
        polyEval S (tbl.getD i []) 1 = polyEval S (tbl.getD (i + 1) []) 0 := by
      intro i hi
      rw [polyEval_one]
      have hne : tbl.getD (i + 1) [] ≠ [] := by
        intro h; have := htbl_rowlen (i + 1) hi; rw [h] at this; simp at this
      have h0 : polyEval S (tbl.getD (i + 1) []) 0 = ((tbl.getD (i + 1) []).getD 0 0 : ℝ) / S := by
        cases hrow : tbl.getD (i + 1) [] with
        | nil => exact absurd hrow hne
        | cons a0 rest => rw [polyEval_zero]; simp
      rw [h0]
      congr 1; exact_mod_cast (by
        by_cases h : i + 1 < aNum
        · rw [htbl_init i (by omega), htbl_init (i + 1) h]
          have hsum_init : sumInt (initRow D S_int) = S_int := by
            have h1 := polyEval_one S (initRow D S_int)
            have h2 := polyEval_initRow hS.ne' D S_int 1
            have h3 : (sumInt (initRow D S_int) : ℝ) = (S_int : ℝ) := by
              have := h1.symm.trans h2
              exact (div_left_inj₀ hS.ne').mp this
            exact_mod_cast h3
          rw [hsum_init]; simp [initRow]
        · have hi' : i + 1 - aNum < active.length := by omega
          have hget : tbl.getD (i + 1) [] = active.getD (i + 1 - aNum) [] := by
            rw [← htbl_act (i + 1 - aNum) hi', show aNum + (i + 1 - aNum) = i + 1 by omega]
          rw [hget, hcont_act (i + 1 - aNum) hi']
          split_ifs with h0'
          · have : i < aNum := by omega
            rw [htbl_init i this]
          · have hi2 : i - aNum < active.length := by omega
            have hprev : tbl.getD i [] = active.getD (i - aNum) [] := by
              rw [← htbl_act (i - aNum) hi2, show aNum + (i - aNum) = i by omega]
            rw [hprev, show i + 1 - aNum - 1 = i - aNum by omega] :
        sumInt (tbl.getD i []) = (tbl.getD (i + 1) []).getD 0 0)
    have hK_pos : 0 < K := by dsimp only [K]; exact_mod_cast (by omega : 0 < aDen)
    let idx : ℝ → ℕ := fun u => min (M - 1) ⌊K * u⌋₊
    let loc : ℝ → ℝ := fun u => K * u - (idx u : ℝ)
    let valFn : ℝ → ℝ := fun u => polyEval S (tbl.getD (idx u) []) (loc u)
    let antiFn : ℝ → ℝ := fun u =>
      (1 / K) * ((∑ i ∈ Finset.range (idx u), polyAnti S (tbl.getD i []) 1) +
        polyAnti S (tbl.getD (idx u) []) (loc u))
    have hloc_bounds : ∀ u, 0 ≤ u → u ≤ Umax →
        idx u < M ∧ 0 ≤ loc u ∧ loc u ≤ 1 ∧ K * u = (idx u : ℝ) + loc u := by
      intro u hu0 huU
      have hKu_nn : 0 ≤ K * u := mul_nonneg hK_pos.le hu0
      have hKu_le : K * u ≤ (M : ℝ) := by
        have := mul_le_mul_of_nonneg_left huU hK_pos.le
        simpa [Umax, mul_div_cancel₀ _ hK_pos.ne'] using this
      have hidx_lt : idx u < M := by
        have : idx u ≤ M - 1 := min_le_left _ _
        omega
      refine ⟨hidx_lt, ?_, ?_, by simp only [loc]; ring⟩
      · have h1 : (idx u : ℝ) ≤ (⌊K * u⌋₊ : ℝ) := by exact_mod_cast min_le_right (M - 1) ⌊K * u⌋₊
        have h2 : (⌊K * u⌋₊ : ℝ) ≤ K * u := Nat.floor_le hKu_nn
        simp only [loc]; linarith
      · by_cases h : ⌊K * u⌋₊ ≤ M - 1
        · have hidx_eq : idx u = ⌊K * u⌋₊ := min_eq_right h
          simp only [loc, hidx_eq]
          linarith [Nat.lt_floor_add_one (K * u)]
        · have hidx_eq : idx u = M - 1 := min_eq_left (by omega)
          simp only [loc, hidx_eq]
          have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
          linarith
    have hcell_val : ∀ j < M, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        valFn (((j : ℝ) + s) / K) = polyEval S (tbl.getD j []) s := by
      intro j hj s hs0 hs1
      have hKu : K * (((j : ℝ) + s) / K) = (j : ℝ) + s := mul_div_cancel₀ _ hK_pos.ne'
      by_cases hs_lt : s < 1
      · have hfl : ⌊K * (((j : ℝ) + s) / K)⌋₊ = j := by
          rw [hKu]
          exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
        have hidx : idx (((j : ℝ) + s) / K) = j := by
          simp only [idx, hfl]; exact min_eq_right (by omega)
        have hloc : loc (((j : ℝ) + s) / K) = s := by simp only [loc, hKu, hidx]; ring
        simp only [valFn, hidx, hloc]
      · have hs_eq : s = 1 := le_antisymm hs1 (le_of_not_gt hs_lt)
        subst hs_eq
        by_cases hj1 : j + 1 < M
        · have hfl : ⌊K * (((j : ℝ) + 1) / K)⌋₊ = j + 1 := by
            rw [hKu, show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
          have hidx : idx (((j : ℝ) + 1) / K) = j + 1 := by
            simp only [idx, hfl]; exact min_eq_right (by omega)
          have hloc : loc (((j : ℝ) + 1) / K) = 0 := by
            simp only [loc, hKu, hidx]; push_cast; ring
          simp only [valFn, hidx, hloc]
          exact (htbl_cont j hj1).symm
        · have hj_eq : j = M - 1 := by omega
          have hfl : ⌊K * (((j : ℝ) + 1) / K)⌋₊ = M := by
            rw [hKu, hj_eq, show ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) by exact_mod_cast (by omega : M - 1 + 1 = M),
              Nat.floor_natCast]
          have hidx : idx (((j : ℝ) + 1) / K) = j := by
            dsimp only [idx]; rw [hfl, hj_eq]; exact min_eq_left (by omega)
          have hloc : loc (((j : ℝ) + 1) / K) = 1 := by simp only [loc, hKu, hidx]; ring
          simp only [valFn, hidx, hloc]
    have hcell_anti : ∀ j < M, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        antiFn (((j : ℝ) + s) / K) =
          (1 / K) * ((∑ i ∈ Finset.range j, polyAnti S (tbl.getD i []) 1) +
            polyAnti S (tbl.getD j []) s) := by
      intro j hj s hs0 hs1
      have hKu : K * (((j : ℝ) + s) / K) = (j : ℝ) + s := mul_div_cancel₀ _ hK_pos.ne'
      by_cases hs_lt : s < 1
      · have hfl : ⌊K * (((j : ℝ) + s) / K)⌋₊ = j := by
          rw [hKu]
          exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
        have hidx : idx (((j : ℝ) + s) / K) = j := by
          simp only [idx, hfl]; exact min_eq_right (by omega)
        have hloc : loc (((j : ℝ) + s) / K) = s := by simp only [loc, hKu, hidx]; ring
        simp only [antiFn, hidx, hloc]
      · have hs_eq : s = 1 := le_antisymm hs1 (le_of_not_gt hs_lt)
        subst hs_eq
        by_cases hj1 : j + 1 < M
        · have hfl : ⌊K * (((j : ℝ) + 1) / K)⌋₊ = j + 1 := by
            rw [hKu, show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
          have hidx : idx (((j : ℝ) + 1) / K) = j + 1 := by
            simp only [idx, hfl]; exact min_eq_right (by omega)
          have hloc : loc (((j : ℝ) + 1) / K) = 0 := by
            simp only [loc, hKu, hidx]; push_cast; ring
          simp only [antiFn, hidx, hloc, polyAnti_zero, add_zero, Finset.sum_range_succ]
        · have hj_eq : j = M - 1 := by omega
          have hfl : ⌊K * (((j : ℝ) + 1) / K)⌋₊ = M := by
            rw [hKu, hj_eq, show ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) by exact_mod_cast (by omega : M - 1 + 1 = M),
              Nat.floor_natCast]
          have hidx : idx (((j : ℝ) + 1) / K) = j := by
            dsimp only [idx]; rw [hfl, hj_eq]; exact min_eq_left (by omega)
          have hloc : loc (((j : ℝ) + 1) / K) = 1 := by simp only [loc, hKu, hidx]; ring
          simp only [antiFn, hidx, hloc]
    let B_tbl : ℝ := (∑ i ∈ Finset.range M, rowNorm (tbl.getD i [])) / S + 1
    let L_tbl : ℝ := ((D + 1 : ℕ) : ℝ) * K * B_tbl
    have hB_pos : 0 < B_tbl := by
      have : 0 ≤ ∑ i ∈ Finset.range M, rowNorm (tbl.getD i []) :=
        Finset.sum_nonneg fun i _ => rowNorm_nonneg _
      positivity
    have hL_pos : 0 < L_tbl := by positivity
    have hrow_le_B : ∀ j < M, rowNorm (tbl.getD j []) / S ≤ B_tbl := fun j hj => by
      have h1 : rowNorm (tbl.getD j []) ≤ ∑ i ∈ Finset.range M, rowNorm (tbl.getD i []) :=
        Finset.single_le_sum (f := fun i => rowNorm (tbl.getD i []))
          (fun i _ => rowNorm_nonneg _) (Finset.mem_range.mpr hj)
      have h2 := div_le_div_of_nonneg_right h1 hS.le
      linarith
    have hpair_props : ∀ d : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Umax → idx b - idx a ≤ d →
        |valFn b - valFn a| ≤ L_tbl * (b - a) ∧
        |antiFn b - antiFn a - (b - a) * valFn a| ≤ L_tbl * (b - a) ^ 2 := by
      intro d
      induction d with
      | zero =>
        intro a b ha0 hab hbU hdiff
        have ha_b := hloc_bounds a ha0 (hab.trans hbU)
        have hb_b := hloc_bounds b (ha0.trans hab) hbU
        have hmono_idx : idx a ≤ idx b := min_le_min_left (M - 1) (Nat.floor_mono (mul_le_mul_of_nonneg_left hab hK_pos.le))
        have heq_idx : idx a = idx b := by omega
        have hba : loc b - loc a = K * (b - a) := by simp only [loc, heq_idx]; ring
        have hloc_le : loc a ≤ loc b := by linarith [mul_nonneg hK_pos.le (sub_nonneg.mpr hab)]
        have hlen_j : ((tbl.getD (idx a) []).length : ℝ) = ((D + 1 : ℕ) : ℝ) := by
          exact_mod_cast htbl_rowlen (idx a) ha_b.1
        have hB_j := hrow_le_B (idx a) ha_b.1
        constructor
        · have hvl := polyEval_lip hS (tbl.getD (idx a) []) ha_b.2.1 hloc_le hb_b.2.2.1
          rw [hlen_j, hba] at hvl
          have h1 : ((D + 1 : ℕ) : ℝ) * (rowNorm (tbl.getD (idx a) []) / S) * (K * (b - a)) ≤ L_tbl * (b - a) := by
            simp only [L_tbl]
            have : ((D + 1 : ℕ) : ℝ) * (rowNorm (tbl.getD (idx a) []) / S) * (K * (b - a)) =
                (((D + 1 : ℕ) : ℝ) * K * (rowNorm (tbl.getD (idx a) []) / S)) * (b - a) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_j (by positivity)) (by linarith)
          simpa only [valFn, heq_idx] using hvl.trans h1
        · have hap := polyAnti_approx_cell hS (tbl.getD (idx a) []) ha_b.2.1 hloc_le hb_b.2.2.1
          rw [hlen_j, hba] at hap
          have heq_a : antiFn b - antiFn a - (b - a) * valFn a =
              (1 / K) * (polyAnti S (tbl.getD (idx a) []) (loc b) -
                polyAnti S (tbl.getD (idx a) []) (loc a) -
                (K * (b - a)) * polyEval S (tbl.getD (idx a) []) (loc a)) := by
            simp only [antiFn, valFn, heq_idx]
            field_simp [hK_pos.ne']; ring
          rw [heq_a, abs_mul, abs_of_pos (by positivity : 0 < 1 / K)]
          have h1 : (1 / K) * (((D + 1 : ℕ) : ℝ) * (rowNorm (tbl.getD (idx a) []) / S) * (K * (b - a)) ^ 2) ≤
              L_tbl * (b - a) ^ 2 := by
            simp only [L_tbl]
            have hsimp : (1 / K) * (((D + 1 : ℕ) : ℝ) * (rowNorm (tbl.getD (idx a) []) / S) * (K * (b - a)) ^ 2) =
                (((D + 1 : ℕ) : ℝ) * K * (rowNorm (tbl.getD (idx a) []) / S)) * (b - a) ^ 2 := by
              field_simp [hK_pos.ne']
            rw [hsimp]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_j (by positivity)) (sq_nonneg _)
          exact (mul_le_mul_of_nonneg_left hap (by positivity)).trans h1
      | succ d ih =>
        intro a b ha0 hab hbU hdiff
        by_cases hsame : idx b - idx a ≤ d
        · exact ih a b ha0 hab hbU hsame
        · have hlt : idx a < idx b := by omega
          have hb_b := hloc_bounds b (ha0.trans hab) hbU
          have ha_b := hloc_bounds a ha0 (hab.trans hbU)
          let c : ℝ := ((idx a + 1 : ℕ) : ℝ) / K
          have hac : a ≤ c := by
            have h1 : K * a ≤ ((idx a + 1 : ℕ) : ℝ) := by push_cast; linarith [ha_b.2.2.1, ha_b.2.2.2]
            exact (le_div_iff₀ hK_pos).mpr (by linarith)
          have hcb : c ≤ b := by
            have h1 : ((idx a + 1 : ℕ) : ℝ) ≤ (idx b : ℝ) := by exact_mod_cast hlt
            have h2 : (idx b : ℝ) ≤ K * b := by linarith [hb_b.2.1, hb_b.2.2.2]
            exact (div_le_iff₀ hK_pos).mpr (by linarith)
          have hc_idx : idx c = idx a + 1 := by
            have hKc : K * c = ((idx a + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ hK_pos.ne'
            have hidxb_le : idx b ≤ M - 1 := min_le_left _ _
            change min (M - 1) ⌊K * c⌋₊ = idx a + 1
            rw [hKc, Nat.floor_natCast]
            exact min_eq_right (by omega)
          have hright := ih c b (ha0.trans hac) hcb hbU (by rw [hc_idx]; omega)
          have hlen_j : ((tbl.getD (idx a) []).length : ℝ) = ((D + 1 : ℕ) : ℝ) := by
            exact_mod_cast htbl_rowlen (idx a) ha_b.1
          have hB_j := hrow_le_B (idx a) ha_b.1
          have hc_eq : c = (((idx a : ℝ) + 1) / K) := by simp only [c]; push_cast; ring
          have hca : 1 - loc a = K * (c - a) := by
            have hKc : K * c = (idx a : ℝ) + 1 := by simp only [c]; push_cast; exact mul_div_cancel₀ _ hK_pos.ne'
            linarith [ha_b.2.2.2]
          have hval_c : valFn c = polyEval S (tbl.getD (idx a) []) 1 := by
            rw [hc_eq]; exact hcell_val (idx a) ha_b.1 1 zero_le_one le_rfl
          have hanti_c : antiFn c = (1 / K) * ((∑ i ∈ Finset.range (idx a), polyAnti S (tbl.getD i []) 1) +
              polyAnti S (tbl.getD (idx a) []) 1) := by
            rw [hc_eq]; exact hcell_anti (idx a) ha_b.1 1 zero_le_one le_rfl
          have hleft_val : |valFn c - valFn a| ≤ L_tbl * (c - a) := by
            rw [hval_c]
            have hvl := polyEval_lip hS (tbl.getD (idx a) []) ha_b.2.1 ha_b.2.2.1 le_rfl
            rw [hlen_j, hca] at hvl
            have h1 : ((D + 1 : ℕ) : ℝ) * (rowNorm (tbl.getD (idx a) []) / S) * (K * (c - a)) ≤ L_tbl * (c - a) := by
              simp only [L_tbl]
              have : ((D + 1 : ℕ) : ℝ) * (rowNorm (tbl.getD (idx a) []) / S) * (K * (c - a)) =
                  (((D + 1 : ℕ) : ℝ) * K * (rowNorm (tbl.getD (idx a) []) / S)) * (c - a) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_j (by positivity)) (by linarith)
            exact hvl.trans h1
          have hleft_anti : |antiFn c - antiFn a - (c - a) * valFn a| ≤ L_tbl * (c - a) ^ 2 := by
            rw [hanti_c]
            have hap := polyAnti_approx_cell hS (tbl.getD (idx a) []) ha_b.2.1 ha_b.2.2.1 le_rfl
            rw [hlen_j, hca] at hap
            have heq_a :
                (1 / K) * ((∑ i ∈ Finset.range (idx a), polyAnti S (tbl.getD i []) 1) +
                  polyAnti S (tbl.getD (idx a) []) 1) - antiFn a - (c - a) * valFn a =
                (1 / K) * (polyAnti S (tbl.getD (idx a) []) 1 -
                  polyAnti S (tbl.getD (idx a) []) (loc a) -
                  (K * (c - a)) * polyEval S (tbl.getD (idx a) []) (loc a)) := by
              dsimp only [antiFn, valFn]; field_simp [hK_pos.ne']; ring
            rw [heq_a, abs_mul, abs_of_pos (by positivity : 0 < 1 / K)]
            have h1 : (1 / K) * (((D + 1 : ℕ) : ℝ) * (rowNorm (tbl.getD (idx a) []) / S) * (K * (c - a)) ^ 2) ≤
                L_tbl * (c - a) ^ 2 := by
              simp only [L_tbl]
              have hsimp : (1 / K) * (((D + 1 : ℕ) : ℝ) * (rowNorm (tbl.getD (idx a) []) / S) * (K * (c - a)) ^ 2) =
                  (((D + 1 : ℕ) : ℝ) * K * (rowNorm (tbl.getD (idx a) []) / S)) * (c - a) ^ 2 := by
                field_simp [hK_pos.ne']
              rw [hsimp]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_j (by positivity)) (sq_nonneg _)
            exact (mul_le_mul_of_nonneg_left hap (by positivity)).trans h1
          constructor
          · have htri := abs_sub_le (valFn b) (valFn c) (valFn a)
            linarith only [htri, hright.1, hleft_val,
              show L_tbl * (b - c) + L_tbl * (c - a) = L_tbl * (b - a) by ring]
          · have hdecomp : antiFn b - antiFn a - (b - a) * valFn a =
                (antiFn b - antiFn c - (b - c) * valFn c) +
                (antiFn c - antiFn a - (c - a) * valFn a) +
                (b - c) * (valFn c - valFn a) := by ring
            rw [hdecomp]
            have h1 := abs_add_le (antiFn b - antiFn c - (b - c) * valFn c +
              (antiFn c - antiFn a - (c - a) * valFn a)) ((b - c) * (valFn c - valFn a))
            have h2 := abs_add_le (antiFn b - antiFn c - (b - c) * valFn c)
              (antiFn c - antiFn a - (c - a) * valFn a)
            have h3 : |(b - c) * (valFn c - valFn a)| ≤ L_tbl * ((b - c) * (c - a)) := by
              rw [abs_mul, abs_of_nonneg (by linarith only [hcb] : 0 ≤ b - c)]
              have := mul_le_mul_of_nonneg_left hleft_val (by linarith only [hcb] : 0 ≤ b - c)
              linarith only [this, show (b - c) * (L_tbl * (c - a)) = L_tbl * ((b - c) * (c - a)) by ring]
            have hsq : L_tbl * (b - c) ^ 2 + L_tbl * (c - a) ^ 2 + L_tbl * ((b - c) * (c - a)) ≤
                L_tbl * (b - a) ^ 2 := by
              have hbc_nn : 0 ≤ b - c := by linarith only [hcb]
              have hca_nn : 0 ≤ c - a := by linarith only [hac]
              have hexp : (b - a) ^ 2 = (b - c) ^ 2 + (c - a) ^ 2 + 2 * ((b - c) * (c - a)) := by ring
              have hprod_nn : 0 ≤ (b - c) * (c - a) := mul_nonneg hbc_nn hca_nn
              nlinarith only [hL_pos, hprod_nn, hexp]
            linarith only [hright.2, hleft_anti, h1, h2, h3, hsq]
    have hidx_diff_le : ∀ x y : ℝ, idx y - idx x ≤ M := fun x y =>
      (Nat.sub_le _ _).trans ((min_le_left (M - 1) _).trans (Nat.sub_le M 1))
    let P : VolterraProfile A Umax := {
      val := valFn
      anti := antiFn
      lip := L_tbl
      bound := B_tbl
      lip_nonneg := hL_pos.le
      bound_nonneg := hB_pos.le
      anti_zero := by
        simp only [antiFn, idx, loc, mul_zero, Nat.floor_zero, min_eq_right (Nat.zero_le _),
          Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero, polyAnti_zero, add_zero, mul_zero]
      val_bound := fun u hu0 huU => by
        have hb := hloc_bounds u hu0 huU
        exact (polyEval_abs_le hS (tbl.getD (idx u) []) hb.2.1 hb.2.2.1).trans (hrow_le_B (idx u) hb.1)
      val_lip := fun u v hu0 huU hv0 hvU => by
        by_cases huv : u ≤ v
        · rw [abs_sub_comm (valFn u), abs_sub_comm u, abs_of_nonneg (by linarith only [huv] : 0 ≤ v - u)]
          exact (hpair_props M u v hu0 huv hvU (hidx_diff_le u v)).1
        · have hvu : v ≤ u := le_of_not_ge huv
          rw [abs_of_nonneg (by linarith only [hvu] : 0 ≤ u - v)]
          exact (hpair_props M v u hv0 hvu huU (hidx_diff_le v u)).1
      anti_approx := fun a b ha0 hab hbU =>
        (hpair_props M a b ha0 hab hbU (hidx_diff_le a b)).2
    }
    have hinit_val : ∀ u, 0 ≤ u → u ≤ A → P.val u = 1 := by
      intro u hu0 huA
      have hKu_le : K * u ≤ (aNum : ℝ) := by
        have := mul_le_mul_of_nonneg_left huA hK_pos.le
        simpa [A, mul_div_cancel₀ _ hK_pos.ne'] using this
      by_cases hlt : K * u < (aNum : ℝ)
      · have hfl : ⌊K * u⌋₊ < aNum := (Nat.floor_lt (mul_nonneg hK_pos.le hu0)).mpr hlt
        have hidx : idx u = ⌊K * u⌋₊ := min_eq_right (by omega)
        change valFn u = 1
        dsimp only [valFn]
        rw [hidx, htbl_init ⌊K * u⌋₊ hfl, polyEval_initRow hS.ne' D S_int, div_self hS.ne']
      · have heq : u = ((aNum - 1 : ℕ) + (1 : ℝ)) / K := by
          have h1 : K * u = (aNum : ℝ) := le_antisymm hKu_le (le_of_not_gt hlt)
          have h2 : ((aNum - 1 : ℕ) : ℝ) + 1 = (aNum : ℝ) := by exact_mod_cast (by omega : aNum - 1 + 1 = aNum)
          rw [h2, ← h1]; field_simp [hK_pos.ne']
        rw [heq]
        change valFn (((aNum - 1 : ℕ) + (1 : ℝ)) / K) = 1
        rw [hcell_val (aNum - 1) (by omega) 1 zero_le_one le_rfl,
          htbl_init (aNum - 1) (by omega), polyEval_initRow hS.ne' D S_int, div_self hS.ne']
    have hinit_anti : ∀ u, 0 ≤ u → u ≤ A → P.anti u = u := by
      intro u hu0 huA
      have hKu_le : K * u ≤ (aNum : ℝ) := by
        have := mul_le_mul_of_nonneg_left huA hK_pos.le
        simpa [A, mul_div_cancel₀ _ hK_pos.ne'] using this
      have hj_le : ∃ j < aNum, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ u = ((j : ℝ) + s) / K := by
        by_cases hlt : K * u < (aNum : ℝ)
        · have hfl : ⌊K * u⌋₊ < aNum := (Nat.floor_lt (mul_nonneg hK_pos.le hu0)).mpr hlt
          refine ⟨⌊K * u⌋₊, hfl, K * u - (⌊K * u⌋₊ : ℝ),
            sub_nonneg.mpr (Nat.floor_le (mul_nonneg hK_pos.le hu0)),
            by linarith [Nat.lt_floor_add_one (K * u)], ?_⟩
          field_simp [hK_pos.ne']; ring
        · refine ⟨aNum - 1, by omega, 1, zero_le_one, le_rfl, ?_⟩
          have h1 : K * u = (aNum : ℝ) := le_antisymm hKu_le (le_of_not_gt hlt)
          have h2 : ((aNum - 1 : ℕ) : ℝ) + 1 = (aNum : ℝ) := by exact_mod_cast (by omega : aNum - 1 + 1 = aNum)
          rw [h2, ← h1]; field_simp [hK_pos.ne']
      obtain ⟨j, hj, s, hs0, hs1, rfl⟩ := hj_le
      change antiFn (((j : ℝ) + s) / K) = ((j : ℝ) + s) / K
      rw [hcell_anti j (by omega) s hs0 hs1]
      have hsum : ∑ i ∈ Finset.range j, polyAnti S (tbl.getD i []) 1 = (j : ℝ) := by
        have h1 : ∀ i ∈ Finset.range j, polyAnti S (tbl.getD i []) 1 = 1 := fun i hi => by
          rw [htbl_init i (by have := Finset.mem_range.mp hi; omega), polyAnti_initRow, div_self hS.ne', one_mul]
        rw [Finset.sum_congr rfl h1]; simp
      rw [hsum, htbl_init j hj, polyAnti_initRow, div_self hS.ne', one_mul]
      ring
    let Dfn : ℝ → ℝ := fun u => u * P.val u - bandOp A P.anti u
    have hD_A : Dfn A = 0 := by
      simp only [Dfn, bandOp_def, hinit_val A (by positivity) le_rfl, mul_one,
        hinit_anti A (by positivity) le_rfl, sub_self, max_self, P.anti_zero]
      have hA1 : A - 1 ≤ 0 := by
        have : (aNum : ℝ) ≤ (aDen : ℝ) := by exact_mod_cast haK.le
        have : A ≤ 1 := (div_le_one hK_pos).mpr this
        linarith
      rw [max_eq_left hA1, P.anti_zero]; ring
    have hcell_D : ∀ i < active.length, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        let j := aNum + i
        |Dfn (((j : ℝ) + s) / K) - Dfn ((j : ℝ) / K)| ≤
          ((rowDefWeightedAux j 0 (active.getD i [])
            ((mkFullTable aNum D S_int active).getD i [])
            (((List.replicate (aDen - aNum) (zeroRow (D + 1)) ++
              mkFullTable aNum D S_int active)).getD i []) w 0 : ℕ) : ℝ) / (K * (LD : ℝ) * S) := by
      intro i hi s hs0 hs1 j
      have hjM : j < M := by omega
      have hrowJ : tbl.getD j [] = active.getD i [] := htbl_act i hi
      have hrowA_eq : (mkFullTable aNum D S_int active).getD i [] = tbl.getD i [] := rfl
      have hrowK_eq : (List.replicate (aDen - aNum) (zeroRow (D + 1)) ++
          mkFullTable aNum D S_int active).getD i [] =
          if j < aDen then zeroRow (D + 1) else tbl.getD (j - aDen) [] := by
        have hrep : (List.replicate (aDen - aNum) (zeroRow (D + 1))).length = aDen - aNum := List.length_replicate
        simp only [List.getD_eq_getElem?_getD]
        split_ifs with hlt
        · rw [List.getElem?_append_left (by omega)]
          simp [show i < aDen - aNum by omega]
        · rw [List.getElem?_append_right (by omega), hrep, show i - (aDen - aNum) = j - aDen by omega]
      have hD_diff : Dfn (((j : ℝ) + s) / K) - Dfn ((j : ℝ) / K) =
          (1 / K) * ((((j : ℝ) + s) * polyEval S (tbl.getD j []) s - (j : ℝ) * polyEval S (tbl.getD j []) 0) -
            (polyAnti S (tbl.getD j []) s - polyAnti S (tbl.getD i []) s +
              polyAnti S (if j < aDen then zeroRow (D + 1) else tbl.getD (j - aDen) []) s)) := by
        have hu1 : ((j : ℝ) + s) / K - A = ((i : ℝ) + s) / K := by
          simp only [A, j]; push_cast; field_simp [hK_pos.ne']; ring
        have hu0 : (j : ℝ) / K - A = ((i : ℝ) + 0) / K := by
          simp only [A, j]; push_cast; field_simp [hK_pos.ne']; ring
        have hj0 : (j : ℝ) / K = ((j : ℝ) + 0) / K := by ring
        have hval_s : P.val (((j : ℝ) + s) / K) = polyEval S (tbl.getD j []) s :=
          hcell_val j hjM s hs0 hs1
        have hval_0 : P.val ((j : ℝ) / K) = polyEval S (tbl.getD j []) 0 := by
          rw [hj0]; exact hcell_val j hjM 0 le_rfl zero_le_one
        have ha_s := hcell_anti j hjM s hs0 hs1
        have ha_0 : P.anti ((j : ℝ) / K) = (1 / K) * (∑ t ∈ Finset.range j, polyAnti S (tbl.getD t []) 1) := by
          rw [hj0]; change antiFn (((j : ℝ) + 0) / K) = _
          rw [hcell_anti j hjM 0 le_rfl zero_le_one, polyAnti_zero, add_zero]
        have haA_s : P.anti (max 0 (((j : ℝ) + s) / K - A)) =
            (1 / K) * ((∑ t ∈ Finset.range i, polyAnti S (tbl.getD t []) 1) + polyAnti S (tbl.getD i []) s) := by
          rw [hu1, max_eq_right (by positivity)]
          exact hcell_anti i (by omega) s hs0 hs1
        have haA_0 : P.anti (max 0 ((j : ℝ) / K - A)) =
            (1 / K) * (∑ t ∈ Finset.range i, polyAnti S (tbl.getD t []) 1) := by
          rw [hu0, max_eq_right (by positivity)]
          change antiFn (((i : ℝ) + 0) / K) = _
          rw [hcell_anti i (by omega) 0 le_rfl zero_le_one, polyAnti_zero, add_zero]
        have haK_diff :
            P.anti (max 0 (((j : ℝ) + s) / K - 1)) - P.anti (max 0 ((j : ℝ) / K - 1)) =
            (1 / K) * polyAnti S (if j < aDen then zeroRow (D + 1) else tbl.getD (j - aDen) []) s := by
          split_ifs with hlt
          · have h1 : ((j : ℝ) + s) / K - 1 ≤ 0 := by
              have : (j : ℝ) + s ≤ (aDen : ℝ) := by
                have : (j : ℝ) + 1 ≤ (aDen : ℝ) := by exact_mod_cast hlt
                linarith
              have : ((j : ℝ) + s) / K ≤ 1 := (div_le_one hK_pos).mpr this
              linarith
            have h2 : (j : ℝ) / K - 1 ≤ 0 := by
              have : (j : ℝ) ≤ (aDen : ℝ) := by exact_mod_cast hlt.le
              have : (j : ℝ) / K ≤ 1 := (div_le_one hK_pos).mpr this
              linarith
            rw [max_eq_left h1, max_eq_left h2, polyAnti_zeroRow, sub_self, mul_zero]
          · have hjge : aDen ≤ j := le_of_not_gt hlt
            have hsub1 : ((j : ℝ) + s) / K - 1 = (((j - aDen : ℕ) : ℝ) + s) / K := by
              have hcast : ((j - aDen : ℕ) : ℝ) = (j : ℝ) - K := by
                simpa [K] using Nat.cast_sub (R := ℝ) hjge
              rw [hcast]; field_simp [hK_pos.ne']; ring
            have hsub0 : (j : ℝ) / K - 1 = (((j - aDen : ℕ) : ℝ) + 0) / K := by
              have hcast : ((j - aDen : ℕ) : ℝ) = (j : ℝ) - K := by
                simpa [K] using Nat.cast_sub (R := ℝ) hjge
              rw [hcast]; field_simp [hK_pos.ne']; ring
            rw [hsub1, hsub0, max_eq_right (by positivity), max_eq_right (by positivity)]
            change antiFn ((((j - aDen : ℕ) : ℝ) + s) / K) - antiFn ((((j - aDen : ℕ) : ℝ) + 0) / K) = _
            rw [hcell_anti (j - aDen) (by omega) s hs0 hs1,
              hcell_anti (j - aDen) (by omega) 0 le_rfl zero_le_one, polyAnti_zero, add_zero]
            ring
        simp only [Dfn, bandOp_def]
        rw [hval_s, hval_0]
        change ((j : ℝ) + s) / K * polyEval S (tbl.getD j []) s -
          (antiFn (((j : ℝ) + s) / K) - P.anti (max 0 (((j : ℝ) + s) / K - A)) +
            P.anti (max 0 (((j : ℝ) + s) / K - 1))) -
          ((j : ℝ) / K * polyEval S (tbl.getD j []) 0 -
            (P.anti ((j : ℝ) / K) - P.anti (max 0 ((j : ℝ) / K - A)) +
              P.anti (max 0 ((j : ℝ) / K - 1)))) = _
        rw [ha_s, ha_0, haA_s, haA_0]
        have hterm1 : ((j : ℝ) + s) / K * polyEval S (tbl.getD j []) s =
            (1 / K) * (((j : ℝ) + s) * polyEval S (tbl.getD j []) s) := by ring
        have hterm0 : (j : ℝ) / K * polyEval S (tbl.getD j []) 0 =
            (1 / K) * ((j : ℝ) * polyEval S (tbl.getD j []) 0) := by ring
        linarith only [haK_diff, hterm1, hterm0]
      rw [hD_diff, abs_mul, abs_of_pos (by positivity : 0 < 1 / K), ← hrowJ, hrowA_eq, hrowK_eq]
      have hlenK : (if j < aDen then zeroRow (D + 1) else tbl.getD (j - aDen) []).length = D + 1 := by
        split_ifs with hlt
        · simp [zeroRow]
        · exact htbl_rowlen (j - aDen) (by omega)
      have hbd := cell_defect_bound (j := j) hS hLD (htbl_rowlen j hjM) (htbl_rowlen i (by omega))
        hlenK hW hw_eq hs0 hs1
      calc (1 / K) * _ ≤ (1 / K) * (((rowDefWeightedAux j 0 _ _ _ w 0 : ℕ) : ℝ) / ((LD : ℝ) * S)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = _ := by ring
    have hD_bound : ∀ u, A ≤ u → u ≤ Umax →
        |u * P.val u - bandOp A P.anti u| ≤ (cumDef : ℝ) / (K * (LD : ℝ) * S) := by
      intro u huA huU
      change |Dfn u| ≤ _
      have hb := hloc_bounds u (by linarith [show 0 < A by positivity]) huU
      have hj_ge : aNum ≤ idx u := by
        have hKu : (aNum : ℝ) ≤ K * u := by
          have := mul_le_mul_of_nonneg_left huA hK_pos.le
          simpa [A, mul_div_cancel₀ _ hK_pos.ne'] using this
        have hfl : aNum ≤ ⌊K * u⌋₊ := Nat.le_floor hKu
        exact le_min (by omega) hfl
      let k := idx u - aNum
      have hk_lt : k < active.length := by omega
      let defAt : ℕ → ℕ := fun i =>
        rowDefWeightedAux (aNum + i) 0 (active.getD i [])
          ((mkFullTable aNum D S_int active).getD i [])
          (((List.replicate (aDen - aNum) (zeroRow (D + 1)) ++
            mkFullTable aNum D S_int active)).getD i []) w 0
      have hgrid : ∀ t ≤ active.length,
          |Dfn (((aNum + t : ℕ) : ℝ) / K)| ≤
            ((∑ i ∈ Finset.range t, defAt i : ℕ) : ℝ) / (K * (LD : ℝ) * S) := by
        intro t ht
        induction t with
        | zero =>
          simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_div]
          change |Dfn A| ≤ 0
          rw [hD_A, abs_zero]
        | succ t ih =>
          have hstep := hcell_D t (by omega) 1 zero_le_one le_rfl
          dsimp only at hstep
          have h1 : (((aNum + (t + 1) : ℕ) : ℝ) / K) = (((aNum + t : ℕ) : ℝ) + 1) / K := by
            push_cast; ring
          rw [h1]
          have htri := abs_sub_le (Dfn ((((aNum + t : ℕ) : ℝ) + 1) / K))
            (Dfn (((aNum + t : ℕ) : ℝ) / K)) 0
          rw [sub_zero, sub_zero] at htri
          conv_rhs => rw [Finset.sum_range_succ, Nat.cast_add, add_div]
          linarith only [ih (by omega), hstep, htri]
      have hu_eq : u = (((aNum + k : ℕ) : ℝ) + loc u) / K := by
        have : aNum + k = idx u := by omega
        rw [this, ← hb.2.2.2]; field_simp [hK_pos.ne']
      have hcur := hcell_D k hk_lt (loc u) hb.2.1 hb.2.2.1
      have hpre := hgrid k (by omega)
      have htri := abs_sub_le (Dfn u) (Dfn (((aNum + k : ℕ) : ℝ) / K)) 0
      rw [sub_zero, sub_zero] at htri
      rw [hu_eq] at htri
      have hsum_le : (∑ i ∈ Finset.range k, defAt i) + defAt k ≤ cumDef := by
        rw [← Finset.sum_range_succ, ← hdef_sum]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hsum_r : (((∑ i ∈ Finset.range k, defAt i) + defAt k : ℕ) : ℝ) ≤ (cumDef : ℝ) :=
        Nat.cast_le.mpr hsum_le
      have hden_pos : 0 < K * (LD : ℝ) * S := by
        have : (0 : ℝ) < LD := by exact_mod_cast hLD
        positivity
      calc |Dfn u|
          ≤ ((∑ i ∈ Finset.range k, defAt i : ℕ) : ℝ) / (K * (LD : ℝ) * S) +
              (defAt k : ℝ) / (K * (LD : ℝ) * S) := by
            rw [hu_eq]; linarith only [hcur, hpre, htri]
        _ = (((∑ i ∈ Finset.range k, defAt i) + defAt k : ℕ) : ℝ) /
              (K * (LD : ℝ) * S) := by push_cast; ring
        _ ≤ (cumDef : ℝ) / (K * (LD : ℝ) * S) := div_le_div_of_nonneg_right hsum_r hden_pos.le
    have hlast_tbl : lastRow = tbl.getD (M - 1) [] := by
      rw [hlast_eq hact_pos, ← htbl_act (active.length - 1) (by omega),
        show aNum + (active.length - 1) = M - 1 by omega]
    refine ⟨P, hinit_val, hD_bound, ?_, ?_⟩
    · rw [hlast_tbl]; exact htbl_rowlen (M - 1) (by omega)
    · intro s hs0 hs1
      rw [hlast_tbl]
      exact hcell_val (M - 1) (by omega) s hs0 hs1

theorem band0_profile_cert :
    let A0 : ℝ := 1807 / 4491
    let U0 : ℝ := 8983 / 4491
    ∃ P0_lo P0_hi : VolterraProfile A0 U0,
      (∀ u, 0 ≤ u → u ≤ A0 → P0_lo.val u ≤ 1 ∧ 1 ≤ P0_hi.val u) ∧
      (∀ u, A0 ≤ u → u ≤ U0 → u * P0_lo.val u ≤ bandOp A0 P0_lo.anti u) ∧
      (∀ u, A0 ≤ u → u ≤ U0 → bandOp A0 P0_hi.anti u ≤ u * P0_hi.val u) ∧
      (526296913043848586696850 : ℝ) / (2 : ℝ) ^ 80 -
        (2 * ((25918517042 : ℝ) / (4491 * 420 * (2 : ℝ) ^ 80)) / A0 ^ 2) * 2 ≤ P0_lo.val 2 := by
  intro A0 U0
  have hS_eq : (scale80 : ℝ) = (2 : ℝ) ^ 80 := by
    have : scale80 = Int.ofNat (2 ^ 80) := by decide +kernel
    rw [this]; norm_num
  have hw_eq : ∀ m < 6 + 1, (weights6.getD m 0 : ℝ) * ((m + 1 : ℕ) : ℝ) = (420 : ℝ) := by
    intro m hm
    interval_cases m <;> norm_num [weights6]
  obtain ⟨P, hinit, hdef, _, hend⟩ := verifyActive_sound (D := 6) (LD := 420)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hS_eq]; positivity) rfl hw_eq GranvilleLumley.VolterraCert.verify_band0_eq
  have hA0_pos : 0 < A0 := by norm_num [A0]
  have hA0_lt1 : A0 < 1 := by norm_num [A0]
  let eps0 : ℝ := (25918517042 : ℝ) / (4491 * 420 * (2 : ℝ) ^ 80)
  have heps0 : 0 ≤ eps0 := by positivity
  have hdef_eps : ∀ u, A0 ≤ u → u ≤ U0 → |u * P.val u - bandOp A0 P.anti u| ≤ eps0 := by
    intro u hu1 hu2
    have h1 := hdef u (by simpa [A0] using hu1) (by simpa [U0] using hu2)
    rw [hS_eq] at h1
    simpa [eps0] using h1
  refine ⟨mkLinearLower hA0_pos P eps0 heps0, mkLinearUpper hA0_pos P eps0 heps0, ?_, ?_, ?_, ?_⟩
  · intro u hu0 huA
    have hi := hinit u hu0 (by simpa [A0] using huA)
    have hC : 0 ≤ (2 * eps0 / A0 ^ 2) * u := by positivity
    simp only [mkLinearLower_val, mkLinearUpper_val, hi]
    exact ⟨by linarith, by linarith⟩
  · exact mkLinearLower_sub hA0_pos hA0_lt1 P heps0 hdef_eps
  · exact mkLinearUpper_sup hA0_pos hA0_lt1 P heps0 hdef_eps
  · have h2eq : (2 : ℝ) = (((8983 - 1 : ℕ) : ℝ) + 0) / ((4491 : ℕ) : ℝ) := by norm_num
    have hp2 := hend 0 le_rfl zero_le_one
    rw [← h2eq, polyEval_zero, hS_eq, Int.ofNat_eq_natCast, Int.cast_natCast] at hp2
    simp only [mkLinearLower_val, hp2]
    norm_num [eps0, A0]

theorem band1_profile_cert :
    let A1 : ℝ := 187 / 546
    let U1max : ℝ := 2714 / 546
    let U1 : ℝ := 8982 / 1807
    let p1 : ℝ := (1638598823950491024628701782940096264650223894460509651639029134868959 : ℝ) /
      ((2 : ℝ) ^ 80 * (1807 : ℝ) ^ 14)
    let E1 : ℝ := (2 * ((2627270564724 : ℝ) / (546 * 360360 * (2 : ℝ) ^ 80)) / A1 ^ 2) * U1
    ∃ P1_lo P1_hi : VolterraProfile A1 U1max,
      (∀ u, 0 ≤ u → u ≤ A1 → P1_lo.val u ≤ 1 ∧ 1 ≤ P1_hi.val u) ∧
      (∀ u, A1 ≤ u → u ≤ U1max → u * P1_lo.val u ≤ bandOp A1 P1_lo.anti u) ∧
      (∀ u, A1 ≤ u → u ≤ U1max → bandOp A1 P1_hi.anti u ≤ u * P1_hi.val u) ∧
      p1 - E1 ≤ P1_lo.val U1 ∧ P1_hi.val U1 ≤ p1 + E1 := by
  intro A1 U1max U1 p1 E1
  have hS_eq : (scale80 : ℝ) = (2 : ℝ) ^ 80 := by
    have : scale80 = Int.ofNat (2 ^ 80) := by decide +kernel
    rw [this]; norm_num
  have hw_eq : ∀ m < 14 + 1, (weights14.getD m 0 : ℝ) * ((m + 1 : ℕ) : ℝ) = (360360 : ℝ) := by
    intro m hm
    interval_cases m <;> norm_num [weights14]
  obtain ⟨P, hinit, hdef, hlast_len, hend⟩ := verifyActive_sound (D := 14) (LD := 360360)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hS_eq]; positivity) rfl hw_eq GranvilleLumley.VolterraCert.verify_band1_eq
  have hA1_pos : 0 < A1 := by norm_num [A1]
  have hA1_lt1 : A1 < 1 := by norm_num [A1]
  let eps1 : ℝ := (2627270564724 : ℝ) / (546 * 360360 * (2 : ℝ) ^ 80)
  have heps1 : 0 ≤ eps1 := by positivity
  have hdef_eps : ∀ u, A1 ≤ u → u ≤ U1max → |u * P.val u - bandOp A1 P.anti u| ≤ eps1 := by
    intro u hu1 hu2
    have h1 := hdef u (by simpa [A1] using hu1) (by simpa [U1max] using hu2)
    rw [hS_eq] at h1
    simpa [eps1] using h1
  have hU1_eq : U1 = (((2714 - 1 : ℕ) : ℝ) + (1781 : ℝ) / (1807 : ℝ)) / ((546 : ℕ) : ℝ) := by
    norm_num [U1]
  have hpU1 := hend ((1781 : ℝ) / (1807 : ℝ)) (by norm_num) (by norm_num)
  rw [← hU1_eq] at hpU1
  have heval := evalPolyScaled_eq (S := (scale80 : ℝ)) (by rw [hS_eq]; positivity) hlast_len
    (tauNum := 1781) (tauDen := 1807) (by norm_num)
  rw [hS_eq] at heval hpU1
  simp only [Nat.cast_ofNat] at heval
  have hval_eq : P.val U1 = p1 := by
    have heq_int : evalPolyScaled
        [Int.ofNat 414055511171944404541091, Int.negSucc 64390919480743953, Int.negSucc 37606570896458, Int.ofNat 1114612970886, Int.negSucc 2997174537, Int.ofNat 1079093, Int.ofNat 4297, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
        1781 1807 =
        1638598823950491024628701782940096264650223894460509651639029134868959 := by
      decide +kernel
    rw [hpU1, ← heval, heq_int]
    simp only [p1]; norm_num
  refine ⟨mkLinearLower hA1_pos P eps1 heps1, mkLinearUpper hA1_pos P eps1 heps1, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu0 huA
    have hi := hinit u hu0 (by simpa [A1] using huA)
    have hC : 0 ≤ (2 * eps1 / A1 ^ 2) * u := by positivity
    simp only [mkLinearLower_val, mkLinearUpper_val, hi]
    exact ⟨by linarith, by linarith⟩
  · exact mkLinearLower_sub hA1_pos hA1_lt1 P heps1 hdef_eps
  · exact mkLinearUpper_sup hA1_pos hA1_lt1 P heps1 hdef_eps
  · simp only [mkLinearLower_val, hval_eq, E1, eps1]; linarith
  · simp only [mkLinearUpper_val, hval_eq, E1, eps1]; linarith

theorem certified_product_gt_target :
    let A0 : ℝ := 1807 / 4491
    let A1 : ℝ := 187 / 546
    let U1 : ℝ := 8982 / 1807
    let g0_lo : ℝ := (526296913043848586696850 : ℝ) / (2 : ℝ) ^ 80 -
      (2 * ((25918517042 : ℝ) / (4491 * 420 * (2 : ℝ) ^ 80)) / A0 ^ 2) * 2
    let p1 : ℝ := (1638598823950491024628701782940096264650223894460509651639029134868959 : ℝ) /
      ((2 : ℝ) ^ 80 * (1807 : ℝ) ^ 14)
    let E1 : ℝ := (2 * ((2627270564724 : ℝ) / (546 * 360360 * (2 : ℝ) ^ 80)) / A1 ^ 2) * U1
    (54099837727421 : ℝ) / (50000000000000 : ℝ) <
      (1 / A0) * g0_lo * ((1 / A1) * (2 * (p1 - E1) - (p1 + E1))) := by
  norm_num

end GranvilleLumley.VolterraBridge
