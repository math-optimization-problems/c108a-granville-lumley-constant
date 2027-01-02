module

public import GranvilleLumley.VolterraCore
public import GranvilleLumley.VolterraData0S0
public import GranvilleLumley.VolterraData0S1
public import GranvilleLumley.VolterraData0S2
public import GranvilleLumley.VolterraData0S3
public import GranvilleLumley.VolterraData1S0
public import GranvilleLumley.VolterraData1S1
public import GranvilleLumley.VolterraData1S2
public import GranvilleLumley.VolterraCert0S0
public import GranvilleLumley.VolterraCert0S1
public import GranvilleLumley.VolterraCert0S2
public import GranvilleLumley.VolterraCert0S3
public import GranvilleLumley.VolterraCert1S0
public import GranvilleLumley.VolterraCert1S1
public import GranvilleLumley.VolterraCert1S2

public section

namespace GranvilleLumley.VolterraCert

open GranvilleLumley.VolterraCore

private theorem replicate_add_local {α : Type} {x : α} (n m : Nat) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem verifyActive_eq_of_len (aNum aDen M D : Nat) (S : Int) (w : List Nat)
    (active : List (List Int)) (hLen : active.length + aNum = M) :
    verifyActive aNum aDen M D S w active =
      checkActiveLoop w aNum (initRow D S) active
        (List.replicate aNum (initRow D S) ++ active)
        (List.replicate (aDen - aNum) (zeroRow (D + 1)) ++ (List.replicate aNum (initRow D S) ++ active))
        0 := by
  unfold verifyActive mkFullTable
  rw [decide_eq_true hLen]

private theorem checkActiveLoop_nil (w : List Nat) (j : Nat) (prev : List Int)
    (lagA lagK : List (List Int)) (acc : Nat) :
    checkActiveLoop w j prev [] lagA lagK acc = some (acc, prev) := rfl

private theorem checkBand0Rows_of_verify (active : List (List Int)) (maxDef : Nat) (minVal : Int)
    (cumDef : Nat) (a0 : Int) (rest : List Int)
    (hv : verifyActive 1807 4491 8983 6 scale80 weights6 active = some (cumDef, a0 :: rest))
    (h1 : decide (cumDef ≤ maxDef) = true) (h2 : decide (minVal ≤ a0) = true) :
    checkBand0Rows active maxDef minVal = true := by
  unfold checkBand0Rows
  rw [hv]
  dsimp only
  rw [h1]
  dsimp only
  exact h2

private theorem checkBand1Rows_of_verify (active : List (List Int)) (maxDef : Nat)
    (minScaled maxScaled : Int) (cumDef : Nat) (lastRow : List Int)
    (hv : verifyActive 187 546 2714 14 scale80 weights14 active = some (cumDef, lastRow))
    (h1 : decide (cumDef ≤ maxDef) = true)
    (h2 : decide (minScaled ≤ evalPolyScaled lastRow 1781 1807) = true)
    (h3 : decide (evalPolyScaled lastRow 1781 1807 ≤ maxScaled) = true) :
    checkBand1Rows active maxDef minScaled maxScaled = true := by
  unfold checkBand1Rows
  rw [hv]
  dsimp only
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  exact h3

@[expose] def band0Active : List (List Int) :=
  GranvilleLumley.VolterraData0S0.rows ++ GranvilleLumley.VolterraData0S1.rows ++ GranvilleLumley.VolterraData0S2.rows ++ GranvilleLumley.VolterraData0S3.rows

@[expose] def band1Active : List (List Int) :=
  GranvilleLumley.VolterraData1S0.rows ++ GranvilleLumley.VolterraData1S1.rows ++ GranvilleLumley.VolterraData1S2.rows

private theorem band0Active_flat :
    band0Active = GranvilleLumley.VolterraData0S0.b0 ++ (GranvilleLumley.VolterraData0S0.b1 ++ (GranvilleLumley.VolterraData0S0.b2 ++ (GranvilleLumley.VolterraData0S0.b3 ++ (GranvilleLumley.VolterraData0S0.b4 ++ (GranvilleLumley.VolterraData0S0.b5 ++ (GranvilleLumley.VolterraData0S0.b6 ++ (GranvilleLumley.VolterraData0S0.b7 ++ (GranvilleLumley.VolterraData0S0.b8 ++ (GranvilleLumley.VolterraData0S1.b9 ++ (GranvilleLumley.VolterraData0S1.b10 ++ (GranvilleLumley.VolterraData0S1.b11 ++ (GranvilleLumley.VolterraData0S1.b12 ++ (GranvilleLumley.VolterraData0S1.b13 ++ (GranvilleLumley.VolterraData0S1.b14 ++ (GranvilleLumley.VolterraData0S1.b15 ++ (GranvilleLumley.VolterraData0S1.b16 ++ (GranvilleLumley.VolterraData0S1.b17 ++ (GranvilleLumley.VolterraData0S2.b18 ++ (GranvilleLumley.VolterraData0S2.b19 ++ (GranvilleLumley.VolterraData0S2.b20 ++ (GranvilleLumley.VolterraData0S2.b21 ++ (GranvilleLumley.VolterraData0S2.b22 ++ (GranvilleLumley.VolterraData0S2.b23 ++ (GranvilleLumley.VolterraData0S2.b24 ++ (GranvilleLumley.VolterraData0S2.b25 ++ (GranvilleLumley.VolterraData0S2.b26 ++ (GranvilleLumley.VolterraData0S3.b27 ++ (GranvilleLumley.VolterraData0S3.b28 ++ (GranvilleLumley.VolterraData0S3.b29 ++ (GranvilleLumley.VolterraData0S3.b30 ++ (GranvilleLumley.VolterraData0S3.b31 ++ (GranvilleLumley.VolterraData0S3.b32 ++ (GranvilleLumley.VolterraData0S3.b33 ++ (GranvilleLumley.VolterraData0S3.b34 ++ (GranvilleLumley.VolterraData0S3.b35))))))))))))))))))))))))))))))))))) := by
  simp only [band0Active, GranvilleLumley.VolterraData0S0.rows, GranvilleLumley.VolterraData0S1.rows, GranvilleLumley.VolterraData0S2.rows, GranvilleLumley.VolterraData0S3.rows, List.append_assoc]

private theorem band0Active_len :
    band0Active.length + 1807 = 8983 := by
  rw [band0Active_flat]
  simp only [List.length_append, GranvilleLumley.VolterraData0S0.b0_len, GranvilleLumley.VolterraData0S0.b1_len, GranvilleLumley.VolterraData0S0.b2_len, GranvilleLumley.VolterraData0S0.b3_len, GranvilleLumley.VolterraData0S0.b4_len, GranvilleLumley.VolterraData0S0.b5_len, GranvilleLumley.VolterraData0S0.b6_len, GranvilleLumley.VolterraData0S0.b7_len, GranvilleLumley.VolterraData0S0.b8_len, GranvilleLumley.VolterraData0S1.b9_len, GranvilleLumley.VolterraData0S1.b10_len, GranvilleLumley.VolterraData0S1.b11_len, GranvilleLumley.VolterraData0S1.b12_len, GranvilleLumley.VolterraData0S1.b13_len, GranvilleLumley.VolterraData0S1.b14_len, GranvilleLumley.VolterraData0S1.b15_len, GranvilleLumley.VolterraData0S1.b16_len, GranvilleLumley.VolterraData0S1.b17_len, GranvilleLumley.VolterraData0S2.b18_len, GranvilleLumley.VolterraData0S2.b19_len, GranvilleLumley.VolterraData0S2.b20_len, GranvilleLumley.VolterraData0S2.b21_len, GranvilleLumley.VolterraData0S2.b22_len, GranvilleLumley.VolterraData0S2.b23_len, GranvilleLumley.VolterraData0S2.b24_len, GranvilleLumley.VolterraData0S2.b25_len, GranvilleLumley.VolterraData0S2.b26_len, GranvilleLumley.VolterraData0S3.b27_len, GranvilleLumley.VolterraData0S3.b28_len, GranvilleLumley.VolterraData0S3.b29_len, GranvilleLumley.VolterraData0S3.b30_len, GranvilleLumley.VolterraData0S3.b31_len, GranvilleLumley.VolterraData0S3.b32_len, GranvilleLumley.VolterraData0S3.b33_len, GranvilleLumley.VolterraData0S3.b34_len, GranvilleLumley.VolterraData0S3.b35_len]

private theorem lagA0_split :
    List.replicate 1807 (initRow 6 scale80) ++ (GranvilleLumley.VolterraData0S0.b0 ++ (GranvilleLumley.VolterraData0S0.b1 ++ (GranvilleLumley.VolterraData0S0.b2 ++ (GranvilleLumley.VolterraData0S0.b3 ++ (GranvilleLumley.VolterraData0S0.b4 ++ (GranvilleLumley.VolterraData0S0.b5 ++ (GranvilleLumley.VolterraData0S0.b6 ++ (GranvilleLumley.VolterraData0S0.b7 ++ (GranvilleLumley.VolterraData0S0.b8 ++ (GranvilleLumley.VolterraData0S1.b9 ++ (GranvilleLumley.VolterraData0S1.b10 ++ (GranvilleLumley.VolterraData0S1.b11 ++ (GranvilleLumley.VolterraData0S1.b12 ++ (GranvilleLumley.VolterraData0S1.b13 ++ (GranvilleLumley.VolterraData0S1.b14 ++ (GranvilleLumley.VolterraData0S1.b15 ++ (GranvilleLumley.VolterraData0S1.b16 ++ (GranvilleLumley.VolterraData0S1.b17 ++ (GranvilleLumley.VolterraData0S2.b18 ++ (GranvilleLumley.VolterraData0S2.b19 ++ (GranvilleLumley.VolterraData0S2.b20 ++ (GranvilleLumley.VolterraData0S2.b21 ++ (GranvilleLumley.VolterraData0S2.b22 ++ (GranvilleLumley.VolterraData0S2.b23 ++ (GranvilleLumley.VolterraData0S2.b24 ++ (GranvilleLumley.VolterraData0S2.b25 ++ (GranvilleLumley.VolterraData0S2.b26 ++ (GranvilleLumley.VolterraData0S3.b27 ++ (GranvilleLumley.VolterraData0S3.b28 ++ (GranvilleLumley.VolterraData0S3.b29 ++ (GranvilleLumley.VolterraData0S3.b30 ++ (GranvilleLumley.VolterraData0S3.b31 ++ (GranvilleLumley.VolterraData0S3.b32 ++ (GranvilleLumley.VolterraData0S3.b33 ++ (GranvilleLumley.VolterraData0S3.b34 ++ (GranvilleLumley.VolterraData0S3.b35)))))))))))))))))))))))))))))))))))) = GranvilleLumley.VolterraCert0S0.lagA_0 ++ (GranvilleLumley.VolterraCert0S0.lagA_1 ++ (GranvilleLumley.VolterraCert0S0.lagA_2 ++ (GranvilleLumley.VolterraCert0S0.lagA_3 ++ (GranvilleLumley.VolterraCert0S0.lagA_4 ++ (GranvilleLumley.VolterraCert0S0.lagA_5 ++ (GranvilleLumley.VolterraCert0S0.lagA_6 ++ (GranvilleLumley.VolterraCert0S0.lagA_7 ++ (GranvilleLumley.VolterraCert0S0.lagA_8 ++ (GranvilleLumley.VolterraCert0S1.lagA_9 ++ (GranvilleLumley.VolterraCert0S1.lagA_10 ++ (GranvilleLumley.VolterraCert0S1.lagA_11 ++ (GranvilleLumley.VolterraCert0S1.lagA_12 ++ (GranvilleLumley.VolterraCert0S1.lagA_13 ++ (GranvilleLumley.VolterraCert0S1.lagA_14 ++ (GranvilleLumley.VolterraCert0S1.lagA_15 ++ (GranvilleLumley.VolterraCert0S1.lagA_16 ++ (GranvilleLumley.VolterraCert0S1.lagA_17 ++ (GranvilleLumley.VolterraCert0S2.lagA_18 ++ (GranvilleLumley.VolterraCert0S2.lagA_19 ++ (GranvilleLumley.VolterraCert0S2.lagA_20 ++ (GranvilleLumley.VolterraCert0S2.lagA_21 ++ (GranvilleLumley.VolterraCert0S2.lagA_22 ++ (GranvilleLumley.VolterraCert0S2.lagA_23 ++ (GranvilleLumley.VolterraCert0S2.lagA_24 ++ (GranvilleLumley.VolterraCert0S2.lagA_25 ++ (GranvilleLumley.VolterraCert0S2.lagA_26 ++ (GranvilleLumley.VolterraCert0S3.lagA_27 ++ (GranvilleLumley.VolterraCert0S3.lagA_28 ++ (GranvilleLumley.VolterraCert0S3.lagA_29 ++ (GranvilleLumley.VolterraCert0S3.lagA_30 ++ (GranvilleLumley.VolterraCert0S3.lagA_31 ++ (GranvilleLumley.VolterraCert0S3.lagA_32 ++ (GranvilleLumley.VolterraCert0S3.lagA_33 ++ (GranvilleLumley.VolterraCert0S3.lagA_34 ++ (GranvilleLumley.VolterraCert0S3.lagA_35 ++ (((GranvilleLumley.VolterraData0S2.b26.drop 169) ++ GranvilleLumley.VolterraData0S3.b27 ++ GranvilleLumley.VolterraData0S3.b28 ++ GranvilleLumley.VolterraData0S3.b29 ++ GranvilleLumley.VolterraData0S3.b30 ++ GranvilleLumley.VolterraData0S3.b31 ++ GranvilleLumley.VolterraData0S3.b32 ++ GranvilleLumley.VolterraData0S3.b33 ++ GranvilleLumley.VolterraData0S3.b34 ++ GranvilleLumley.VolterraData0S3.b35))))))))))))))))))))))))))))))))))))) := by
  conv =>
    lhs
    rw [show List.replicate 1807 (initRow 6 scale80) = List.replicate 1800 (initRow 6 scale80) ++ List.replicate 7 (initRow 6 scale80) from replicate_add_local (n := 1800) (m := 7)]
    rw [show List.replicate 1800 (initRow 6 scale80) = List.replicate 1600 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 1600) (m := 200)]
    rw [show List.replicate 1600 (initRow 6 scale80) = List.replicate 1400 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 1400) (m := 200)]
    rw [show List.replicate 1400 (initRow 6 scale80) = List.replicate 1200 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 1200) (m := 200)]
    rw [show List.replicate 1200 (initRow 6 scale80) = List.replicate 1000 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 1000) (m := 200)]
    rw [show List.replicate 1000 (initRow 6 scale80) = List.replicate 800 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 800) (m := 200)]
    rw [show List.replicate 800 (initRow 6 scale80) = List.replicate 600 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 600) (m := 200)]
    rw [show List.replicate 600 (initRow 6 scale80) = List.replicate 400 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 400) (m := 200)]
    rw [show List.replicate 400 (initRow 6 scale80) = List.replicate 200 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 200) (m := 200)]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S0.b0]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S0.b1]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S0.b2]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S0.b3]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S0.b4]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S0.b5]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S0.b6]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S0.b7]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S0.b8]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S1.b9]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S1.b10]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S1.b11]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S1.b12]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S1.b13]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S1.b14]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S1.b15]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S1.b16]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S1.b17]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S2.b18]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S2.b19]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S2.b20]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S2.b21]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S2.b22]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S2.b23]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S2.b24]
    rw [← List.take_append_drop 193 GranvilleLumley.VolterraData0S2.b25]
    rw [← List.take_append_drop 169 GranvilleLumley.VolterraData0S2.b26]
  conv =>
    rhs
    simp only [GranvilleLumley.VolterraCert0S0.lagA_0, GranvilleLumley.VolterraCert0S0.lagA_1, GranvilleLumley.VolterraCert0S0.lagA_2, GranvilleLumley.VolterraCert0S0.lagA_3, GranvilleLumley.VolterraCert0S0.lagA_4, GranvilleLumley.VolterraCert0S0.lagA_5, GranvilleLumley.VolterraCert0S0.lagA_6, GranvilleLumley.VolterraCert0S0.lagA_7, GranvilleLumley.VolterraCert0S0.lagA_8, GranvilleLumley.VolterraCert0S1.lagA_9, GranvilleLumley.VolterraCert0S1.lagA_10, GranvilleLumley.VolterraCert0S1.lagA_11, GranvilleLumley.VolterraCert0S1.lagA_12, GranvilleLumley.VolterraCert0S1.lagA_13, GranvilleLumley.VolterraCert0S1.lagA_14, GranvilleLumley.VolterraCert0S1.lagA_15, GranvilleLumley.VolterraCert0S1.lagA_16, GranvilleLumley.VolterraCert0S1.lagA_17, GranvilleLumley.VolterraCert0S2.lagA_18, GranvilleLumley.VolterraCert0S2.lagA_19, GranvilleLumley.VolterraCert0S2.lagA_20, GranvilleLumley.VolterraCert0S2.lagA_21, GranvilleLumley.VolterraCert0S2.lagA_22, GranvilleLumley.VolterraCert0S2.lagA_23, GranvilleLumley.VolterraCert0S2.lagA_24, GranvilleLumley.VolterraCert0S2.lagA_25, GranvilleLumley.VolterraCert0S2.lagA_26, GranvilleLumley.VolterraCert0S3.lagA_27, GranvilleLumley.VolterraCert0S3.lagA_28, GranvilleLumley.VolterraCert0S3.lagA_29, GranvilleLumley.VolterraCert0S3.lagA_30, GranvilleLumley.VolterraCert0S3.lagA_31, GranvilleLumley.VolterraCert0S3.lagA_32, GranvilleLumley.VolterraCert0S3.lagA_33, GranvilleLumley.VolterraCert0S3.lagA_34, GranvilleLumley.VolterraCert0S3.lagA_35]
  simp only [List.append_assoc]

private theorem lagK0_split :
    List.replicate 2684 (zeroRow 7) ++ (List.replicate 1807 (initRow 6 scale80) ++ (GranvilleLumley.VolterraData0S0.b0 ++ (GranvilleLumley.VolterraData0S0.b1 ++ (GranvilleLumley.VolterraData0S0.b2 ++ (GranvilleLumley.VolterraData0S0.b3 ++ (GranvilleLumley.VolterraData0S0.b4 ++ (GranvilleLumley.VolterraData0S0.b5 ++ (GranvilleLumley.VolterraData0S0.b6 ++ (GranvilleLumley.VolterraData0S0.b7 ++ (GranvilleLumley.VolterraData0S0.b8 ++ (GranvilleLumley.VolterraData0S1.b9 ++ (GranvilleLumley.VolterraData0S1.b10 ++ (GranvilleLumley.VolterraData0S1.b11 ++ (GranvilleLumley.VolterraData0S1.b12 ++ (GranvilleLumley.VolterraData0S1.b13 ++ (GranvilleLumley.VolterraData0S1.b14 ++ (GranvilleLumley.VolterraData0S1.b15 ++ (GranvilleLumley.VolterraData0S1.b16 ++ (GranvilleLumley.VolterraData0S1.b17 ++ (GranvilleLumley.VolterraData0S2.b18 ++ (GranvilleLumley.VolterraData0S2.b19 ++ (GranvilleLumley.VolterraData0S2.b20 ++ (GranvilleLumley.VolterraData0S2.b21 ++ (GranvilleLumley.VolterraData0S2.b22 ++ (GranvilleLumley.VolterraData0S2.b23 ++ (GranvilleLumley.VolterraData0S2.b24 ++ (GranvilleLumley.VolterraData0S2.b25 ++ (GranvilleLumley.VolterraData0S2.b26 ++ (GranvilleLumley.VolterraData0S3.b27 ++ (GranvilleLumley.VolterraData0S3.b28 ++ (GranvilleLumley.VolterraData0S3.b29 ++ (GranvilleLumley.VolterraData0S3.b30 ++ (GranvilleLumley.VolterraData0S3.b31 ++ (GranvilleLumley.VolterraData0S3.b32 ++ (GranvilleLumley.VolterraData0S3.b33 ++ (GranvilleLumley.VolterraData0S3.b34 ++ (GranvilleLumley.VolterraData0S3.b35))))))))))))))))))))))))))))))))))))) = GranvilleLumley.VolterraCert0S0.lagK_0 ++ (GranvilleLumley.VolterraCert0S0.lagK_1 ++ (GranvilleLumley.VolterraCert0S0.lagK_2 ++ (GranvilleLumley.VolterraCert0S0.lagK_3 ++ (GranvilleLumley.VolterraCert0S0.lagK_4 ++ (GranvilleLumley.VolterraCert0S0.lagK_5 ++ (GranvilleLumley.VolterraCert0S0.lagK_6 ++ (GranvilleLumley.VolterraCert0S0.lagK_7 ++ (GranvilleLumley.VolterraCert0S0.lagK_8 ++ (GranvilleLumley.VolterraCert0S1.lagK_9 ++ (GranvilleLumley.VolterraCert0S1.lagK_10 ++ (GranvilleLumley.VolterraCert0S1.lagK_11 ++ (GranvilleLumley.VolterraCert0S1.lagK_12 ++ (GranvilleLumley.VolterraCert0S1.lagK_13 ++ (GranvilleLumley.VolterraCert0S1.lagK_14 ++ (GranvilleLumley.VolterraCert0S1.lagK_15 ++ (GranvilleLumley.VolterraCert0S1.lagK_16 ++ (GranvilleLumley.VolterraCert0S1.lagK_17 ++ (GranvilleLumley.VolterraCert0S2.lagK_18 ++ (GranvilleLumley.VolterraCert0S2.lagK_19 ++ (GranvilleLumley.VolterraCert0S2.lagK_20 ++ (GranvilleLumley.VolterraCert0S2.lagK_21 ++ (GranvilleLumley.VolterraCert0S2.lagK_22 ++ (GranvilleLumley.VolterraCert0S2.lagK_23 ++ (GranvilleLumley.VolterraCert0S2.lagK_24 ++ (GranvilleLumley.VolterraCert0S2.lagK_25 ++ (GranvilleLumley.VolterraCert0S2.lagK_26 ++ (GranvilleLumley.VolterraCert0S3.lagK_27 ++ (GranvilleLumley.VolterraCert0S3.lagK_28 ++ (GranvilleLumley.VolterraCert0S3.lagK_29 ++ (GranvilleLumley.VolterraCert0S3.lagK_30 ++ (GranvilleLumley.VolterraCert0S3.lagK_31 ++ (GranvilleLumley.VolterraCert0S3.lagK_32 ++ (GranvilleLumley.VolterraCert0S3.lagK_33 ++ (GranvilleLumley.VolterraCert0S3.lagK_34 ++ (GranvilleLumley.VolterraCert0S3.lagK_35 ++ (((GranvilleLumley.VolterraData0S1.b13.drop 85) ++ GranvilleLumley.VolterraData0S1.b14 ++ GranvilleLumley.VolterraData0S1.b15 ++ GranvilleLumley.VolterraData0S1.b16 ++ GranvilleLumley.VolterraData0S1.b17 ++ GranvilleLumley.VolterraData0S2.b18 ++ GranvilleLumley.VolterraData0S2.b19 ++ GranvilleLumley.VolterraData0S2.b20 ++ GranvilleLumley.VolterraData0S2.b21 ++ GranvilleLumley.VolterraData0S2.b22 ++ GranvilleLumley.VolterraData0S2.b23 ++ GranvilleLumley.VolterraData0S2.b24 ++ GranvilleLumley.VolterraData0S2.b25 ++ GranvilleLumley.VolterraData0S2.b26 ++ GranvilleLumley.VolterraData0S3.b27 ++ GranvilleLumley.VolterraData0S3.b28 ++ GranvilleLumley.VolterraData0S3.b29 ++ GranvilleLumley.VolterraData0S3.b30 ++ GranvilleLumley.VolterraData0S3.b31 ++ GranvilleLumley.VolterraData0S3.b32 ++ GranvilleLumley.VolterraData0S3.b33 ++ GranvilleLumley.VolterraData0S3.b34 ++ GranvilleLumley.VolterraData0S3.b35))))))))))))))))))))))))))))))))))))) := by
  conv =>
    lhs
    rw [show List.replicate 2684 (zeroRow 7) = List.replicate 2600 (zeroRow 7) ++ List.replicate 84 (zeroRow 7) from replicate_add_local (n := 2600) (m := 84)]
    rw [show List.replicate 2600 (zeroRow 7) = List.replicate 2400 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 2400) (m := 200)]
    rw [show List.replicate 2400 (zeroRow 7) = List.replicate 2200 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 2200) (m := 200)]
    rw [show List.replicate 2200 (zeroRow 7) = List.replicate 2000 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 2000) (m := 200)]
    rw [show List.replicate 2000 (zeroRow 7) = List.replicate 1800 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 1800) (m := 200)]
    rw [show List.replicate 1800 (zeroRow 7) = List.replicate 1600 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 1600) (m := 200)]
    rw [show List.replicate 1600 (zeroRow 7) = List.replicate 1400 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 1400) (m := 200)]
    rw [show List.replicate 1400 (zeroRow 7) = List.replicate 1200 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 1200) (m := 200)]
    rw [show List.replicate 1200 (zeroRow 7) = List.replicate 1000 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 1000) (m := 200)]
    rw [show List.replicate 1000 (zeroRow 7) = List.replicate 800 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 800) (m := 200)]
    rw [show List.replicate 800 (zeroRow 7) = List.replicate 600 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 600) (m := 200)]
    rw [show List.replicate 600 (zeroRow 7) = List.replicate 400 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 400) (m := 200)]
    rw [show List.replicate 400 (zeroRow 7) = List.replicate 200 (zeroRow 7) ++ List.replicate 200 (zeroRow 7) from replicate_add_local (n := 200) (m := 200)]
    rw [show List.replicate 1807 (initRow 6 scale80) = List.replicate 1716 (initRow 6 scale80) ++ List.replicate 91 (initRow 6 scale80) from replicate_add_local (n := 1716) (m := 91)]
    rw [show List.replicate 1716 (initRow 6 scale80) = List.replicate 1516 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 1516) (m := 200)]
    rw [show List.replicate 1516 (initRow 6 scale80) = List.replicate 1316 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 1316) (m := 200)]
    rw [show List.replicate 1316 (initRow 6 scale80) = List.replicate 1116 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 1116) (m := 200)]
    rw [show List.replicate 1116 (initRow 6 scale80) = List.replicate 916 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 916) (m := 200)]
    rw [show List.replicate 916 (initRow 6 scale80) = List.replicate 716 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 716) (m := 200)]
    rw [show List.replicate 716 (initRow 6 scale80) = List.replicate 516 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 516) (m := 200)]
    rw [show List.replicate 516 (initRow 6 scale80) = List.replicate 316 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 316) (m := 200)]
    rw [show List.replicate 316 (initRow 6 scale80) = List.replicate 116 (initRow 6 scale80) ++ List.replicate 200 (initRow 6 scale80) from replicate_add_local (n := 116) (m := 200)]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S0.b0]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S0.b1]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S0.b2]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S0.b3]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S0.b4]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S0.b5]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S0.b6]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S0.b7]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S0.b8]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S1.b9]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S1.b10]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S1.b11]
    rw [← List.take_append_drop 109 GranvilleLumley.VolterraData0S1.b12]
    rw [← List.take_append_drop 85 GranvilleLumley.VolterraData0S1.b13]
  conv =>
    rhs
    simp only [GranvilleLumley.VolterraCert0S0.lagK_0, GranvilleLumley.VolterraCert0S0.lagK_1, GranvilleLumley.VolterraCert0S0.lagK_2, GranvilleLumley.VolterraCert0S0.lagK_3, GranvilleLumley.VolterraCert0S0.lagK_4, GranvilleLumley.VolterraCert0S0.lagK_5, GranvilleLumley.VolterraCert0S0.lagK_6, GranvilleLumley.VolterraCert0S0.lagK_7, GranvilleLumley.VolterraCert0S0.lagK_8, GranvilleLumley.VolterraCert0S1.lagK_9, GranvilleLumley.VolterraCert0S1.lagK_10, GranvilleLumley.VolterraCert0S1.lagK_11, GranvilleLumley.VolterraCert0S1.lagK_12, GranvilleLumley.VolterraCert0S1.lagK_13, GranvilleLumley.VolterraCert0S1.lagK_14, GranvilleLumley.VolterraCert0S1.lagK_15, GranvilleLumley.VolterraCert0S1.lagK_16, GranvilleLumley.VolterraCert0S1.lagK_17, GranvilleLumley.VolterraCert0S2.lagK_18, GranvilleLumley.VolterraCert0S2.lagK_19, GranvilleLumley.VolterraCert0S2.lagK_20, GranvilleLumley.VolterraCert0S2.lagK_21, GranvilleLumley.VolterraCert0S2.lagK_22, GranvilleLumley.VolterraCert0S2.lagK_23, GranvilleLumley.VolterraCert0S2.lagK_24, GranvilleLumley.VolterraCert0S2.lagK_25, GranvilleLumley.VolterraCert0S2.lagK_26, GranvilleLumley.VolterraCert0S3.lagK_27, GranvilleLumley.VolterraCert0S3.lagK_28, GranvilleLumley.VolterraCert0S3.lagK_29, GranvilleLumley.VolterraCert0S3.lagK_30, GranvilleLumley.VolterraCert0S3.lagK_31, GranvilleLumley.VolterraCert0S3.lagK_32, GranvilleLumley.VolterraCert0S3.lagK_33, GranvilleLumley.VolterraCert0S3.lagK_34, GranvilleLumley.VolterraCert0S3.lagK_35]
  simp only [List.append_assoc]

theorem verify_band0_eq :
    verifyActive 1807 4491 8983 6 scale80 weights6 band0Active =
      some (25918517042, [Int.ofNat 526296913043848586696850, Int.negSucc 40554925841878079162, Int.ofNat 4675634190241277, Int.ofNat 2796986859179, Int.negSucc 771179709, Int.ofNat 168246, Int.negSucc 35]) := by
  rw [verifyActive_eq_of_len 1807 4491 8983 6 scale80 weights6 band0Active band0Active_len]
  rw [band0Active_flat]
  rw [show 4491 - 1807 = 2684 from rfl, show 6 + 1 = 7 from rfl]
  rw [lagK0_split, lagA0_split]
  rw [checkActiveLoop_step_chunk weights6 1807 _ GranvilleLumley.VolterraData0S0.b0 _ GranvilleLumley.VolterraCert0S0.lagA_0 _ GranvilleLumley.VolterraCert0S0.lagK_0 _ 0 543298121 _ 200 2007 543298121 GranvilleLumley.VolterraData0S0.b0_len GranvilleLumley.VolterraCert0S0.lagA_0_len GranvilleLumley.VolterraCert0S0.lagK_0_len rfl rfl GranvilleLumley.VolterraCert0S0.seg_0]
  rw [checkActiveLoop_step_chunk weights6 2007 _ GranvilleLumley.VolterraData0S0.b1 _ GranvilleLumley.VolterraCert0S0.lagA_1 _ GranvilleLumley.VolterraCert0S0.lagK_1 _ 543298121 438161131 _ 200 2207 981459252 GranvilleLumley.VolterraData0S0.b1_len GranvilleLumley.VolterraCert0S0.lagA_1_len GranvilleLumley.VolterraCert0S0.lagK_1_len rfl rfl GranvilleLumley.VolterraCert0S0.seg_1]
  rw [checkActiveLoop_step_chunk weights6 2207 _ GranvilleLumley.VolterraData0S0.b2 _ GranvilleLumley.VolterraCert0S0.lagA_2 _ GranvilleLumley.VolterraCert0S0.lagK_2 _ 981459252 390909673 _ 200 2407 1372368925 GranvilleLumley.VolterraData0S0.b2_len GranvilleLumley.VolterraCert0S0.lagA_2_len GranvilleLumley.VolterraCert0S0.lagK_2_len rfl rfl GranvilleLumley.VolterraCert0S0.seg_2]
  rw [checkActiveLoop_step_chunk weights6 2407 _ GranvilleLumley.VolterraData0S0.b3 _ GranvilleLumley.VolterraCert0S0.lagA_3 _ GranvilleLumley.VolterraCert0S0.lagK_3 _ 1372368925 370696837 _ 200 2607 1743065762 GranvilleLumley.VolterraData0S0.b3_len GranvilleLumley.VolterraCert0S0.lagA_3_len GranvilleLumley.VolterraCert0S0.lagK_3_len rfl rfl GranvilleLumley.VolterraCert0S0.seg_3]
  rw [checkActiveLoop_step_chunk weights6 2607 _ GranvilleLumley.VolterraData0S0.b4 _ GranvilleLumley.VolterraCert0S0.lagA_4 _ GranvilleLumley.VolterraCert0S0.lagK_4 _ 1743065762 379870466 _ 200 2807 2122936228 GranvilleLumley.VolterraData0S0.b4_len GranvilleLumley.VolterraCert0S0.lagA_4_len GranvilleLumley.VolterraCert0S0.lagK_4_len rfl rfl GranvilleLumley.VolterraCert0S0.seg_4]
  rw [checkActiveLoop_step_chunk weights6 2807 _ GranvilleLumley.VolterraData0S0.b5 _ GranvilleLumley.VolterraCert0S0.lagA_5 _ GranvilleLumley.VolterraCert0S0.lagK_5 _ 2122936228 380273823 _ 200 3007 2503210051 GranvilleLumley.VolterraData0S0.b5_len GranvilleLumley.VolterraCert0S0.lagA_5_len GranvilleLumley.VolterraCert0S0.lagK_5_len rfl rfl GranvilleLumley.VolterraCert0S0.seg_5]
  rw [checkActiveLoop_step_chunk weights6 3007 _ GranvilleLumley.VolterraData0S0.b6 _ GranvilleLumley.VolterraCert0S0.lagA_6 _ GranvilleLumley.VolterraCert0S0.lagK_6 _ 2503210051 411019568 _ 200 3207 2914229619 GranvilleLumley.VolterraData0S0.b6_len GranvilleLumley.VolterraCert0S0.lagA_6_len GranvilleLumley.VolterraCert0S0.lagK_6_len rfl rfl GranvilleLumley.VolterraCert0S0.seg_6]
  rw [checkActiveLoop_step_chunk weights6 3207 _ GranvilleLumley.VolterraData0S0.b7 _ GranvilleLumley.VolterraCert0S0.lagA_7 _ GranvilleLumley.VolterraCert0S0.lagK_7 _ 2914229619 424483880 _ 200 3407 3338713499 GranvilleLumley.VolterraData0S0.b7_len GranvilleLumley.VolterraCert0S0.lagA_7_len GranvilleLumley.VolterraCert0S0.lagK_7_len rfl rfl GranvilleLumley.VolterraCert0S0.seg_7]
  rw [checkActiveLoop_step_chunk weights6 3407 _ GranvilleLumley.VolterraData0S0.b8 _ GranvilleLumley.VolterraCert0S0.lagA_8 _ GranvilleLumley.VolterraCert0S0.lagK_8 _ 3338713499 443466764 _ 200 3607 3782180263 GranvilleLumley.VolterraData0S0.b8_len GranvilleLumley.VolterraCert0S0.lagA_8_len GranvilleLumley.VolterraCert0S0.lagK_8_len rfl rfl GranvilleLumley.VolterraCert0S0.seg_8]
  rw [checkActiveLoop_step_chunk weights6 3607 _ GranvilleLumley.VolterraData0S1.b9 _ GranvilleLumley.VolterraCert0S1.lagA_9 _ GranvilleLumley.VolterraCert0S1.lagK_9 _ 3782180263 608664037 _ 200 3807 4390844300 GranvilleLumley.VolterraData0S1.b9_len GranvilleLumley.VolterraCert0S1.lagA_9_len GranvilleLumley.VolterraCert0S1.lagK_9_len rfl rfl GranvilleLumley.VolterraCert0S1.seg_9]
  rw [checkActiveLoop_step_chunk weights6 3807 _ GranvilleLumley.VolterraData0S1.b10 _ GranvilleLumley.VolterraCert0S1.lagA_10 _ GranvilleLumley.VolterraCert0S1.lagK_10 _ 4390844300 586244072 _ 200 4007 4977088372 GranvilleLumley.VolterraData0S1.b10_len GranvilleLumley.VolterraCert0S1.lagA_10_len GranvilleLumley.VolterraCert0S1.lagK_10_len rfl rfl GranvilleLumley.VolterraCert0S1.seg_10]
  rw [checkActiveLoop_step_chunk weights6 4007 _ GranvilleLumley.VolterraData0S1.b11 _ GranvilleLumley.VolterraCert0S1.lagA_11 _ GranvilleLumley.VolterraCert0S1.lagK_11 _ 4977088372 575427907 _ 200 4207 5552516279 GranvilleLumley.VolterraData0S1.b11_len GranvilleLumley.VolterraCert0S1.lagA_11_len GranvilleLumley.VolterraCert0S1.lagK_11_len rfl rfl GranvilleLumley.VolterraCert0S1.seg_11]
  rw [checkActiveLoop_step_chunk weights6 4207 _ GranvilleLumley.VolterraData0S1.b12 _ GranvilleLumley.VolterraCert0S1.lagA_12 _ GranvilleLumley.VolterraCert0S1.lagK_12 _ 5552516279 577341265 _ 200 4407 6129857544 GranvilleLumley.VolterraData0S1.b12_len GranvilleLumley.VolterraCert0S1.lagA_12_len GranvilleLumley.VolterraCert0S1.lagK_12_len rfl rfl GranvilleLumley.VolterraCert0S1.seg_12]
  rw [checkActiveLoop_step_chunk weights6 4407 _ GranvilleLumley.VolterraData0S1.b13 _ GranvilleLumley.VolterraCert0S1.lagA_13 _ GranvilleLumley.VolterraCert0S1.lagK_13 _ 6129857544 585448997 _ 200 4607 6715306541 GranvilleLumley.VolterraData0S1.b13_len GranvilleLumley.VolterraCert0S1.lagA_13_len GranvilleLumley.VolterraCert0S1.lagK_13_len rfl rfl GranvilleLumley.VolterraCert0S1.seg_13]
  rw [checkActiveLoop_step_chunk weights6 4607 _ GranvilleLumley.VolterraData0S1.b14 _ GranvilleLumley.VolterraCert0S1.lagA_14 _ GranvilleLumley.VolterraCert0S1.lagK_14 _ 6715306541 620694776 _ 200 4807 7336001317 GranvilleLumley.VolterraData0S1.b14_len GranvilleLumley.VolterraCert0S1.lagA_14_len GranvilleLumley.VolterraCert0S1.lagK_14_len rfl rfl GranvilleLumley.VolterraCert0S1.seg_14]
  rw [checkActiveLoop_step_chunk weights6 4807 _ GranvilleLumley.VolterraData0S1.b15 _ GranvilleLumley.VolterraCert0S1.lagA_15 _ GranvilleLumley.VolterraCert0S1.lagK_15 _ 7336001317 614199982 _ 200 5007 7950201299 GranvilleLumley.VolterraData0S1.b15_len GranvilleLumley.VolterraCert0S1.lagA_15_len GranvilleLumley.VolterraCert0S1.lagK_15_len rfl rfl GranvilleLumley.VolterraCert0S1.seg_15]
  rw [checkActiveLoop_step_chunk weights6 5007 _ GranvilleLumley.VolterraData0S1.b16 _ GranvilleLumley.VolterraCert0S1.lagA_16 _ GranvilleLumley.VolterraCert0S1.lagK_16 _ 7950201299 656062897 _ 200 5207 8606264196 GranvilleLumley.VolterraData0S1.b16_len GranvilleLumley.VolterraCert0S1.lagA_16_len GranvilleLumley.VolterraCert0S1.lagK_16_len rfl rfl GranvilleLumley.VolterraCert0S1.seg_16]
  rw [checkActiveLoop_step_chunk weights6 5207 _ GranvilleLumley.VolterraData0S1.b17 _ GranvilleLumley.VolterraCert0S1.lagA_17 _ GranvilleLumley.VolterraCert0S1.lagK_17 _ 8606264196 682922653 _ 200 5407 9289186849 GranvilleLumley.VolterraData0S1.b17_len GranvilleLumley.VolterraCert0S1.lagA_17_len GranvilleLumley.VolterraCert0S1.lagK_17_len rfl rfl GranvilleLumley.VolterraCert0S1.seg_17]
  rw [checkActiveLoop_step_chunk weights6 5407 _ GranvilleLumley.VolterraData0S2.b18 _ GranvilleLumley.VolterraCert0S2.lagA_18 _ GranvilleLumley.VolterraCert0S2.lagK_18 _ 9289186849 718348407 _ 200 5607 10007535256 GranvilleLumley.VolterraData0S2.b18_len GranvilleLumley.VolterraCert0S2.lagA_18_len GranvilleLumley.VolterraCert0S2.lagK_18_len rfl rfl GranvilleLumley.VolterraCert0S2.seg_18]
  rw [checkActiveLoop_step_chunk weights6 5607 _ GranvilleLumley.VolterraData0S2.b19 _ GranvilleLumley.VolterraCert0S2.lagA_19 _ GranvilleLumley.VolterraCert0S2.lagK_19 _ 10007535256 754601201 _ 200 5807 10762136457 GranvilleLumley.VolterraData0S2.b19_len GranvilleLumley.VolterraCert0S2.lagA_19_len GranvilleLumley.VolterraCert0S2.lagK_19_len rfl rfl GranvilleLumley.VolterraCert0S2.seg_19]
  rw [checkActiveLoop_step_chunk weights6 5807 _ GranvilleLumley.VolterraData0S2.b20 _ GranvilleLumley.VolterraCert0S2.lagA_20 _ GranvilleLumley.VolterraCert0S2.lagK_20 _ 10762136457 750740507 _ 200 6007 11512876964 GranvilleLumley.VolterraData0S2.b20_len GranvilleLumley.VolterraCert0S2.lagA_20_len GranvilleLumley.VolterraCert0S2.lagK_20_len rfl rfl GranvilleLumley.VolterraCert0S2.seg_20]
  rw [checkActiveLoop_step_chunk weights6 6007 _ GranvilleLumley.VolterraData0S2.b21 _ GranvilleLumley.VolterraCert0S2.lagA_21 _ GranvilleLumley.VolterraCert0S2.lagK_21 _ 11512876964 768968170 _ 200 6207 12281845134 GranvilleLumley.VolterraData0S2.b21_len GranvilleLumley.VolterraCert0S2.lagA_21_len GranvilleLumley.VolterraCert0S2.lagK_21_len rfl rfl GranvilleLumley.VolterraCert0S2.seg_21]
  rw [checkActiveLoop_step_chunk weights6 6207 _ GranvilleLumley.VolterraData0S2.b22 _ GranvilleLumley.VolterraCert0S2.lagA_22 _ GranvilleLumley.VolterraCert0S2.lagK_22 _ 12281845134 858230361 _ 200 6407 13140075495 GranvilleLumley.VolterraData0S2.b22_len GranvilleLumley.VolterraCert0S2.lagA_22_len GranvilleLumley.VolterraCert0S2.lagK_22_len rfl rfl GranvilleLumley.VolterraCert0S2.seg_22]
  rw [checkActiveLoop_step_chunk weights6 6407 _ GranvilleLumley.VolterraData0S2.b23 _ GranvilleLumley.VolterraCert0S2.lagA_23 _ GranvilleLumley.VolterraCert0S2.lagK_23 _ 13140075495 857870413 _ 200 6607 13997945908 GranvilleLumley.VolterraData0S2.b23_len GranvilleLumley.VolterraCert0S2.lagA_23_len GranvilleLumley.VolterraCert0S2.lagK_23_len rfl rfl GranvilleLumley.VolterraCert0S2.seg_23]
  rw [checkActiveLoop_step_chunk weights6 6607 _ GranvilleLumley.VolterraData0S2.b24 _ GranvilleLumley.VolterraCert0S2.lagA_24 _ GranvilleLumley.VolterraCert0S2.lagK_24 _ 13997945908 891486339 _ 200 6807 14889432247 GranvilleLumley.VolterraData0S2.b24_len GranvilleLumley.VolterraCert0S2.lagA_24_len GranvilleLumley.VolterraCert0S2.lagK_24_len rfl rfl GranvilleLumley.VolterraCert0S2.seg_24]
  rw [checkActiveLoop_step_chunk weights6 6807 _ GranvilleLumley.VolterraData0S2.b25 _ GranvilleLumley.VolterraCert0S2.lagA_25 _ GranvilleLumley.VolterraCert0S2.lagK_25 _ 14889432247 901605372 _ 200 7007 15791037619 GranvilleLumley.VolterraData0S2.b25_len GranvilleLumley.VolterraCert0S2.lagA_25_len GranvilleLumley.VolterraCert0S2.lagK_25_len rfl rfl GranvilleLumley.VolterraCert0S2.seg_25]
  rw [checkActiveLoop_step_chunk weights6 7007 _ GranvilleLumley.VolterraData0S2.b26 _ GranvilleLumley.VolterraCert0S2.lagA_26 _ GranvilleLumley.VolterraCert0S2.lagK_26 _ 15791037619 909759858 _ 200 7207 16700797477 GranvilleLumley.VolterraData0S2.b26_len GranvilleLumley.VolterraCert0S2.lagA_26_len GranvilleLumley.VolterraCert0S2.lagK_26_len rfl rfl GranvilleLumley.VolterraCert0S2.seg_26]
  rw [checkActiveLoop_step_chunk weights6 7207 _ GranvilleLumley.VolterraData0S3.b27 _ GranvilleLumley.VolterraCert0S3.lagA_27 _ GranvilleLumley.VolterraCert0S3.lagK_27 _ 16700797477 961669341 _ 200 7407 17662466818 GranvilleLumley.VolterraData0S3.b27_len GranvilleLumley.VolterraCert0S3.lagA_27_len GranvilleLumley.VolterraCert0S3.lagK_27_len rfl rfl GranvilleLumley.VolterraCert0S3.seg_27]
  rw [checkActiveLoop_step_chunk weights6 7407 _ GranvilleLumley.VolterraData0S3.b28 _ GranvilleLumley.VolterraCert0S3.lagA_28 _ GranvilleLumley.VolterraCert0S3.lagK_28 _ 17662466818 937933067 _ 200 7607 18600399885 GranvilleLumley.VolterraData0S3.b28_len GranvilleLumley.VolterraCert0S3.lagA_28_len GranvilleLumley.VolterraCert0S3.lagK_28_len rfl rfl GranvilleLumley.VolterraCert0S3.seg_28]
  rw [checkActiveLoop_step_chunk weights6 7607 _ GranvilleLumley.VolterraData0S3.b29 _ GranvilleLumley.VolterraCert0S3.lagA_29 _ GranvilleLumley.VolterraCert0S3.lagK_29 _ 18600399885 977689569 _ 200 7807 19578089454 GranvilleLumley.VolterraData0S3.b29_len GranvilleLumley.VolterraCert0S3.lagA_29_len GranvilleLumley.VolterraCert0S3.lagK_29_len rfl rfl GranvilleLumley.VolterraCert0S3.seg_29]
  rw [checkActiveLoop_step_chunk weights6 7807 _ GranvilleLumley.VolterraData0S3.b30 _ GranvilleLumley.VolterraCert0S3.lagA_30 _ GranvilleLumley.VolterraCert0S3.lagK_30 _ 19578089454 1007925995 _ 200 8007 20586015449 GranvilleLumley.VolterraData0S3.b30_len GranvilleLumley.VolterraCert0S3.lagA_30_len GranvilleLumley.VolterraCert0S3.lagK_30_len rfl rfl GranvilleLumley.VolterraCert0S3.seg_30]
  rw [checkActiveLoop_step_chunk weights6 8007 _ GranvilleLumley.VolterraData0S3.b31 _ GranvilleLumley.VolterraCert0S3.lagA_31 _ GranvilleLumley.VolterraCert0S3.lagK_31 _ 20586015449 1041475020 _ 200 8207 21627490469 GranvilleLumley.VolterraData0S3.b31_len GranvilleLumley.VolterraCert0S3.lagA_31_len GranvilleLumley.VolterraCert0S3.lagK_31_len rfl rfl GranvilleLumley.VolterraCert0S3.seg_31]
  rw [checkActiveLoop_step_chunk weights6 8207 _ GranvilleLumley.VolterraData0S3.b32 _ GranvilleLumley.VolterraCert0S3.lagA_32 _ GranvilleLumley.VolterraCert0S3.lagK_32 _ 21627490469 1101878187 _ 200 8407 22729368656 GranvilleLumley.VolterraData0S3.b32_len GranvilleLumley.VolterraCert0S3.lagA_32_len GranvilleLumley.VolterraCert0S3.lagK_32_len rfl rfl GranvilleLumley.VolterraCert0S3.seg_32]
  rw [checkActiveLoop_step_chunk weights6 8407 _ GranvilleLumley.VolterraData0S3.b33 _ GranvilleLumley.VolterraCert0S3.lagA_33 _ GranvilleLumley.VolterraCert0S3.lagK_33 _ 22729368656 1077453998 _ 200 8607 23806822654 GranvilleLumley.VolterraData0S3.b33_len GranvilleLumley.VolterraCert0S3.lagA_33_len GranvilleLumley.VolterraCert0S3.lagK_33_len rfl rfl GranvilleLumley.VolterraCert0S3.seg_33]
  rw [checkActiveLoop_step_chunk weights6 8607 _ GranvilleLumley.VolterraData0S3.b34 _ GranvilleLumley.VolterraCert0S3.lagA_34 _ GranvilleLumley.VolterraCert0S3.lagK_34 _ 23806822654 1115859354 _ 200 8807 24922682008 GranvilleLumley.VolterraData0S3.b34_len GranvilleLumley.VolterraCert0S3.lagA_34_len GranvilleLumley.VolterraCert0S3.lagK_34_len rfl rfl GranvilleLumley.VolterraCert0S3.seg_34]
  rw [← List.append_nil GranvilleLumley.VolterraData0S3.b35]
  rw [checkActiveLoop_step_chunk weights6 8807 _ GranvilleLumley.VolterraData0S3.b35 _ GranvilleLumley.VolterraCert0S3.lagA_35 _ GranvilleLumley.VolterraCert0S3.lagK_35 _ 24922682008 995835034 _ 176 8983 25918517042 GranvilleLumley.VolterraData0S3.b35_len GranvilleLumley.VolterraCert0S3.lagA_35_len GranvilleLumley.VolterraCert0S3.lagK_35_len rfl rfl GranvilleLumley.VolterraCert0S3.seg_35]
  exact checkActiveLoop_nil _ _ _ _ _ _


private theorem band1Active_flat :
    band1Active = GranvilleLumley.VolterraData1S0.b0 ++ (GranvilleLumley.VolterraData1S0.b1 ++ (GranvilleLumley.VolterraData1S0.b2 ++ (GranvilleLumley.VolterraData1S0.b3 ++ (GranvilleLumley.VolterraData1S0.b4 ++ (GranvilleLumley.VolterraData1S0.b5 ++ (GranvilleLumley.VolterraData1S0.b6 ++ (GranvilleLumley.VolterraData1S0.b7 ++ (GranvilleLumley.VolterraData1S0.b8 ++ (GranvilleLumley.VolterraData1S1.b9 ++ (GranvilleLumley.VolterraData1S1.b10 ++ (GranvilleLumley.VolterraData1S1.b11 ++ (GranvilleLumley.VolterraData1S1.b12 ++ (GranvilleLumley.VolterraData1S1.b13 ++ (GranvilleLumley.VolterraData1S1.b14 ++ (GranvilleLumley.VolterraData1S1.b15 ++ (GranvilleLumley.VolterraData1S1.b16 ++ (GranvilleLumley.VolterraData1S1.b17 ++ (GranvilleLumley.VolterraData1S2.b18 ++ (GranvilleLumley.VolterraData1S2.b19 ++ (GranvilleLumley.VolterraData1S2.b20 ++ (GranvilleLumley.VolterraData1S2.b21 ++ (GranvilleLumley.VolterraData1S2.b22 ++ (GranvilleLumley.VolterraData1S2.b23 ++ (GranvilleLumley.VolterraData1S2.b24 ++ (GranvilleLumley.VolterraData1S2.b25))))))))))))))))))))))))) := by
  simp only [band1Active, GranvilleLumley.VolterraData1S0.rows, GranvilleLumley.VolterraData1S1.rows, GranvilleLumley.VolterraData1S2.rows, List.append_assoc]

private theorem band1Active_len :
    band1Active.length + 187 = 2714 := by
  rw [band1Active_flat]
  simp only [List.length_append, GranvilleLumley.VolterraData1S0.b0_len, GranvilleLumley.VolterraData1S0.b1_len, GranvilleLumley.VolterraData1S0.b2_len, GranvilleLumley.VolterraData1S0.b3_len, GranvilleLumley.VolterraData1S0.b4_len, GranvilleLumley.VolterraData1S0.b5_len, GranvilleLumley.VolterraData1S0.b6_len, GranvilleLumley.VolterraData1S0.b7_len, GranvilleLumley.VolterraData1S0.b8_len, GranvilleLumley.VolterraData1S1.b9_len, GranvilleLumley.VolterraData1S1.b10_len, GranvilleLumley.VolterraData1S1.b11_len, GranvilleLumley.VolterraData1S1.b12_len, GranvilleLumley.VolterraData1S1.b13_len, GranvilleLumley.VolterraData1S1.b14_len, GranvilleLumley.VolterraData1S1.b15_len, GranvilleLumley.VolterraData1S1.b16_len, GranvilleLumley.VolterraData1S1.b17_len, GranvilleLumley.VolterraData1S2.b18_len, GranvilleLumley.VolterraData1S2.b19_len, GranvilleLumley.VolterraData1S2.b20_len, GranvilleLumley.VolterraData1S2.b21_len, GranvilleLumley.VolterraData1S2.b22_len, GranvilleLumley.VolterraData1S2.b23_len, GranvilleLumley.VolterraData1S2.b24_len, GranvilleLumley.VolterraData1S2.b25_len]

private theorem lagA1_split :
    List.replicate 187 (initRow 14 scale80) ++ (GranvilleLumley.VolterraData1S0.b0 ++ (GranvilleLumley.VolterraData1S0.b1 ++ (GranvilleLumley.VolterraData1S0.b2 ++ (GranvilleLumley.VolterraData1S0.b3 ++ (GranvilleLumley.VolterraData1S0.b4 ++ (GranvilleLumley.VolterraData1S0.b5 ++ (GranvilleLumley.VolterraData1S0.b6 ++ (GranvilleLumley.VolterraData1S0.b7 ++ (GranvilleLumley.VolterraData1S0.b8 ++ (GranvilleLumley.VolterraData1S1.b9 ++ (GranvilleLumley.VolterraData1S1.b10 ++ (GranvilleLumley.VolterraData1S1.b11 ++ (GranvilleLumley.VolterraData1S1.b12 ++ (GranvilleLumley.VolterraData1S1.b13 ++ (GranvilleLumley.VolterraData1S1.b14 ++ (GranvilleLumley.VolterraData1S1.b15 ++ (GranvilleLumley.VolterraData1S1.b16 ++ (GranvilleLumley.VolterraData1S1.b17 ++ (GranvilleLumley.VolterraData1S2.b18 ++ (GranvilleLumley.VolterraData1S2.b19 ++ (GranvilleLumley.VolterraData1S2.b20 ++ (GranvilleLumley.VolterraData1S2.b21 ++ (GranvilleLumley.VolterraData1S2.b22 ++ (GranvilleLumley.VolterraData1S2.b23 ++ (GranvilleLumley.VolterraData1S2.b24 ++ (GranvilleLumley.VolterraData1S2.b25)))))))))))))))))))))))))) = GranvilleLumley.VolterraCert1S0.lagA_0 ++ (GranvilleLumley.VolterraCert1S0.lagA_1 ++ (GranvilleLumley.VolterraCert1S0.lagA_2 ++ (GranvilleLumley.VolterraCert1S0.lagA_3 ++ (GranvilleLumley.VolterraCert1S0.lagA_4 ++ (GranvilleLumley.VolterraCert1S0.lagA_5 ++ (GranvilleLumley.VolterraCert1S0.lagA_6 ++ (GranvilleLumley.VolterraCert1S0.lagA_7 ++ (GranvilleLumley.VolterraCert1S0.lagA_8 ++ (GranvilleLumley.VolterraCert1S1.lagA_9 ++ (GranvilleLumley.VolterraCert1S1.lagA_10 ++ (GranvilleLumley.VolterraCert1S1.lagA_11 ++ (GranvilleLumley.VolterraCert1S1.lagA_12 ++ (GranvilleLumley.VolterraCert1S1.lagA_13 ++ (GranvilleLumley.VolterraCert1S1.lagA_14 ++ (GranvilleLumley.VolterraCert1S1.lagA_15 ++ (GranvilleLumley.VolterraCert1S1.lagA_16 ++ (GranvilleLumley.VolterraCert1S1.lagA_17 ++ (GranvilleLumley.VolterraCert1S2.lagA_18 ++ (GranvilleLumley.VolterraCert1S2.lagA_19 ++ (GranvilleLumley.VolterraCert1S2.lagA_20 ++ (GranvilleLumley.VolterraCert1S2.lagA_21 ++ (GranvilleLumley.VolterraCert1S2.lagA_22 ++ (GranvilleLumley.VolterraCert1S2.lagA_23 ++ (GranvilleLumley.VolterraCert1S2.lagA_24 ++ (GranvilleLumley.VolterraCert1S2.lagA_25 ++ (((GranvilleLumley.VolterraData1S2.b23.drop 40) ++ GranvilleLumley.VolterraData1S2.b24 ++ GranvilleLumley.VolterraData1S2.b25))))))))))))))))))))))))))) := by
  conv =>
    lhs
    rw [show List.replicate 187 (initRow 14 scale80) = List.replicate 100 (initRow 14 scale80) ++ List.replicate 87 (initRow 14 scale80) from replicate_add_local (n := 100) (m := 87)]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S0.b0]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S0.b1]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S0.b2]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S0.b3]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S0.b4]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S0.b5]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S0.b6]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S0.b7]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S0.b8]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S1.b9]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S1.b10]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S1.b11]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S1.b12]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S1.b13]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S1.b14]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S1.b15]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S1.b16]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S1.b17]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S2.b18]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S2.b19]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S2.b20]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S2.b21]
    rw [← List.take_append_drop 13 GranvilleLumley.VolterraData1S2.b22]
    rw [list_split_3 GranvilleLumley.VolterraData1S2.b23 13 27]
    rw [show 13 + 27 = 40 from rfl]
  conv =>
    rhs
    simp only [GranvilleLumley.VolterraCert1S0.lagA_0, GranvilleLumley.VolterraCert1S0.lagA_1, GranvilleLumley.VolterraCert1S0.lagA_2, GranvilleLumley.VolterraCert1S0.lagA_3, GranvilleLumley.VolterraCert1S0.lagA_4, GranvilleLumley.VolterraCert1S0.lagA_5, GranvilleLumley.VolterraCert1S0.lagA_6, GranvilleLumley.VolterraCert1S0.lagA_7, GranvilleLumley.VolterraCert1S0.lagA_8, GranvilleLumley.VolterraCert1S1.lagA_9, GranvilleLumley.VolterraCert1S1.lagA_10, GranvilleLumley.VolterraCert1S1.lagA_11, GranvilleLumley.VolterraCert1S1.lagA_12, GranvilleLumley.VolterraCert1S1.lagA_13, GranvilleLumley.VolterraCert1S1.lagA_14, GranvilleLumley.VolterraCert1S1.lagA_15, GranvilleLumley.VolterraCert1S1.lagA_16, GranvilleLumley.VolterraCert1S1.lagA_17, GranvilleLumley.VolterraCert1S2.lagA_18, GranvilleLumley.VolterraCert1S2.lagA_19, GranvilleLumley.VolterraCert1S2.lagA_20, GranvilleLumley.VolterraCert1S2.lagA_21, GranvilleLumley.VolterraCert1S2.lagA_22, GranvilleLumley.VolterraCert1S2.lagA_23, GranvilleLumley.VolterraCert1S2.lagA_24, GranvilleLumley.VolterraCert1S2.lagA_25]
  simp only [List.append_assoc]

private theorem lagK1_split :
    List.replicate 359 (zeroRow 15) ++ (List.replicate 187 (initRow 14 scale80) ++ (GranvilleLumley.VolterraData1S0.b0 ++ (GranvilleLumley.VolterraData1S0.b1 ++ (GranvilleLumley.VolterraData1S0.b2 ++ (GranvilleLumley.VolterraData1S0.b3 ++ (GranvilleLumley.VolterraData1S0.b4 ++ (GranvilleLumley.VolterraData1S0.b5 ++ (GranvilleLumley.VolterraData1S0.b6 ++ (GranvilleLumley.VolterraData1S0.b7 ++ (GranvilleLumley.VolterraData1S0.b8 ++ (GranvilleLumley.VolterraData1S1.b9 ++ (GranvilleLumley.VolterraData1S1.b10 ++ (GranvilleLumley.VolterraData1S1.b11 ++ (GranvilleLumley.VolterraData1S1.b12 ++ (GranvilleLumley.VolterraData1S1.b13 ++ (GranvilleLumley.VolterraData1S1.b14 ++ (GranvilleLumley.VolterraData1S1.b15 ++ (GranvilleLumley.VolterraData1S1.b16 ++ (GranvilleLumley.VolterraData1S1.b17 ++ (GranvilleLumley.VolterraData1S2.b18 ++ (GranvilleLumley.VolterraData1S2.b19 ++ (GranvilleLumley.VolterraData1S2.b20 ++ (GranvilleLumley.VolterraData1S2.b21 ++ (GranvilleLumley.VolterraData1S2.b22 ++ (GranvilleLumley.VolterraData1S2.b23 ++ (GranvilleLumley.VolterraData1S2.b24 ++ (GranvilleLumley.VolterraData1S2.b25))))))))))))))))))))))))))) = GranvilleLumley.VolterraCert1S0.lagK_0 ++ (GranvilleLumley.VolterraCert1S0.lagK_1 ++ (GranvilleLumley.VolterraCert1S0.lagK_2 ++ (GranvilleLumley.VolterraCert1S0.lagK_3 ++ (GranvilleLumley.VolterraCert1S0.lagK_4 ++ (GranvilleLumley.VolterraCert1S0.lagK_5 ++ (GranvilleLumley.VolterraCert1S0.lagK_6 ++ (GranvilleLumley.VolterraCert1S0.lagK_7 ++ (GranvilleLumley.VolterraCert1S0.lagK_8 ++ (GranvilleLumley.VolterraCert1S1.lagK_9 ++ (GranvilleLumley.VolterraCert1S1.lagK_10 ++ (GranvilleLumley.VolterraCert1S1.lagK_11 ++ (GranvilleLumley.VolterraCert1S1.lagK_12 ++ (GranvilleLumley.VolterraCert1S1.lagK_13 ++ (GranvilleLumley.VolterraCert1S1.lagK_14 ++ (GranvilleLumley.VolterraCert1S1.lagK_15 ++ (GranvilleLumley.VolterraCert1S1.lagK_16 ++ (GranvilleLumley.VolterraCert1S1.lagK_17 ++ (GranvilleLumley.VolterraCert1S2.lagK_18 ++ (GranvilleLumley.VolterraCert1S2.lagK_19 ++ (GranvilleLumley.VolterraCert1S2.lagK_20 ++ (GranvilleLumley.VolterraCert1S2.lagK_21 ++ (GranvilleLumley.VolterraCert1S2.lagK_22 ++ (GranvilleLumley.VolterraCert1S2.lagK_23 ++ (GranvilleLumley.VolterraCert1S2.lagK_24 ++ (GranvilleLumley.VolterraCert1S2.lagK_25 ++ (((GranvilleLumley.VolterraData1S2.b19.drop 81) ++ GranvilleLumley.VolterraData1S2.b20 ++ GranvilleLumley.VolterraData1S2.b21 ++ GranvilleLumley.VolterraData1S2.b22 ++ GranvilleLumley.VolterraData1S2.b23 ++ GranvilleLumley.VolterraData1S2.b24 ++ GranvilleLumley.VolterraData1S2.b25))))))))))))))))))))))))))) := by
  conv =>
    lhs
    rw [show List.replicate 359 (zeroRow 15) = List.replicate 300 (zeroRow 15) ++ List.replicate 59 (zeroRow 15) from replicate_add_local (n := 300) (m := 59)]
    rw [show List.replicate 300 (zeroRow 15) = List.replicate 200 (zeroRow 15) ++ List.replicate 100 (zeroRow 15) from replicate_add_local (n := 200) (m := 100)]
    rw [show List.replicate 200 (zeroRow 15) = List.replicate 100 (zeroRow 15) ++ List.replicate 100 (zeroRow 15) from replicate_add_local (n := 100) (m := 100)]
    rw [show List.replicate 187 (initRow 14 scale80) = List.replicate 141 (initRow 14 scale80) ++ List.replicate 46 (initRow 14 scale80) from replicate_add_local (n := 141) (m := 46)]
    rw [show List.replicate 141 (initRow 14 scale80) = List.replicate 41 (initRow 14 scale80) ++ List.replicate 100 (initRow 14 scale80) from replicate_add_local (n := 41) (m := 100)]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S0.b0]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S0.b1]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S0.b2]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S0.b3]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S0.b4]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S0.b5]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S0.b6]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S0.b7]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S0.b8]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S1.b9]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S1.b10]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S1.b11]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S1.b12]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S1.b13]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S1.b14]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S1.b15]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S1.b16]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S1.b17]
    rw [← List.take_append_drop 54 GranvilleLumley.VolterraData1S2.b18]
    rw [list_split_3 GranvilleLumley.VolterraData1S2.b19 54 27]
    rw [show 54 + 27 = 81 from rfl]
  conv =>
    rhs
    simp only [GranvilleLumley.VolterraCert1S0.lagK_0, GranvilleLumley.VolterraCert1S0.lagK_1, GranvilleLumley.VolterraCert1S0.lagK_2, GranvilleLumley.VolterraCert1S0.lagK_3, GranvilleLumley.VolterraCert1S0.lagK_4, GranvilleLumley.VolterraCert1S0.lagK_5, GranvilleLumley.VolterraCert1S0.lagK_6, GranvilleLumley.VolterraCert1S0.lagK_7, GranvilleLumley.VolterraCert1S0.lagK_8, GranvilleLumley.VolterraCert1S1.lagK_9, GranvilleLumley.VolterraCert1S1.lagK_10, GranvilleLumley.VolterraCert1S1.lagK_11, GranvilleLumley.VolterraCert1S1.lagK_12, GranvilleLumley.VolterraCert1S1.lagK_13, GranvilleLumley.VolterraCert1S1.lagK_14, GranvilleLumley.VolterraCert1S1.lagK_15, GranvilleLumley.VolterraCert1S1.lagK_16, GranvilleLumley.VolterraCert1S1.lagK_17, GranvilleLumley.VolterraCert1S2.lagK_18, GranvilleLumley.VolterraCert1S2.lagK_19, GranvilleLumley.VolterraCert1S2.lagK_20, GranvilleLumley.VolterraCert1S2.lagK_21, GranvilleLumley.VolterraCert1S2.lagK_22, GranvilleLumley.VolterraCert1S2.lagK_23, GranvilleLumley.VolterraCert1S2.lagK_24, GranvilleLumley.VolterraCert1S2.lagK_25]
  simp only [List.append_assoc]

theorem verify_band1_eq :
    verifyActive 187 546 2714 14 scale80 weights14 band1Active =
      some (2627270564724, [Int.ofNat 414055511171944404541091, Int.negSucc 64390919480743953, Int.negSucc 37606570896458, Int.ofNat 1114612970886, Int.negSucc 2997174537, Int.ofNat 1079093, Int.ofNat 4297, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  rw [verifyActive_eq_of_len 187 546 2714 14 scale80 weights14 band1Active band1Active_len]
  rw [band1Active_flat]
  rw [show 546 - 187 = 359 from rfl, show 14 + 1 = 15 from rfl]
  rw [lagK1_split, lagA1_split]
  rw [checkActiveLoop_step_chunk weights14 187 _ GranvilleLumley.VolterraData1S0.b0 _ GranvilleLumley.VolterraCert1S0.lagA_0 _ GranvilleLumley.VolterraCert1S0.lagK_0 _ 0 20047539135 _ 100 287 20047539135 GranvilleLumley.VolterraData1S0.b0_len GranvilleLumley.VolterraCert1S0.lagA_0_len GranvilleLumley.VolterraCert1S0.lagK_0_len rfl rfl GranvilleLumley.VolterraCert1S0.seg_0]
  rw [checkActiveLoop_step_chunk weights14 287 _ GranvilleLumley.VolterraData1S0.b1 _ GranvilleLumley.VolterraCert1S0.lagA_1 _ GranvilleLumley.VolterraCert1S0.lagK_1 _ 20047539135 27422606640 _ 100 387 47470145775 GranvilleLumley.VolterraData1S0.b1_len GranvilleLumley.VolterraCert1S0.lagA_1_len GranvilleLumley.VolterraCert1S0.lagK_1_len rfl rfl GranvilleLumley.VolterraCert1S0.seg_1]
  rw [checkActiveLoop_step_chunk weights14 387 _ GranvilleLumley.VolterraData1S0.b2 _ GranvilleLumley.VolterraCert1S0.lagA_2 _ GranvilleLumley.VolterraCert1S0.lagK_2 _ 47470145775 36855298714 _ 100 487 84325444489 GranvilleLumley.VolterraData1S0.b2_len GranvilleLumley.VolterraCert1S0.lagA_2_len GranvilleLumley.VolterraCert1S0.lagK_2_len rfl rfl GranvilleLumley.VolterraCert1S0.seg_2]
  rw [checkActiveLoop_step_chunk weights14 487 _ GranvilleLumley.VolterraData1S0.b3 _ GranvilleLumley.VolterraCert1S0.lagA_3 _ GranvilleLumley.VolterraCert1S0.lagK_3 _ 84325444489 43470788790 _ 100 587 127796233279 GranvilleLumley.VolterraData1S0.b3_len GranvilleLumley.VolterraCert1S0.lagA_3_len GranvilleLumley.VolterraCert1S0.lagK_3_len rfl rfl GranvilleLumley.VolterraCert1S0.seg_3]
  rw [checkActiveLoop_step_chunk weights14 587 _ GranvilleLumley.VolterraData1S0.b4 _ GranvilleLumley.VolterraCert1S0.lagA_4 _ GranvilleLumley.VolterraCert1S0.lagK_4 _ 127796233279 51182891903 _ 100 687 178979125182 GranvilleLumley.VolterraData1S0.b4_len GranvilleLumley.VolterraCert1S0.lagA_4_len GranvilleLumley.VolterraCert1S0.lagK_4_len rfl rfl GranvilleLumley.VolterraCert1S0.seg_4]
  rw [checkActiveLoop_step_chunk weights14 687 _ GranvilleLumley.VolterraData1S0.b5 _ GranvilleLumley.VolterraCert1S0.lagA_5 _ GranvilleLumley.VolterraCert1S0.lagK_5 _ 178979125182 59362072146 _ 100 787 238341197328 GranvilleLumley.VolterraData1S0.b5_len GranvilleLumley.VolterraCert1S0.lagA_5_len GranvilleLumley.VolterraCert1S0.lagK_5_len rfl rfl GranvilleLumley.VolterraCert1S0.seg_5]
  rw [checkActiveLoop_step_chunk weights14 787 _ GranvilleLumley.VolterraData1S0.b6 _ GranvilleLumley.VolterraCert1S0.lagA_6 _ GranvilleLumley.VolterraCert1S0.lagK_6 _ 238341197328 66373701823 _ 100 887 304714899151 GranvilleLumley.VolterraData1S0.b6_len GranvilleLumley.VolterraCert1S0.lagA_6_len GranvilleLumley.VolterraCert1S0.lagK_6_len rfl rfl GranvilleLumley.VolterraCert1S0.seg_6]
  rw [checkActiveLoop_step_chunk weights14 887 _ GranvilleLumley.VolterraData1S0.b7 _ GranvilleLumley.VolterraCert1S0.lagA_7 _ GranvilleLumley.VolterraCert1S0.lagK_7 _ 304714899151 73551534342 _ 100 987 378266433493 GranvilleLumley.VolterraData1S0.b7_len GranvilleLumley.VolterraCert1S0.lagA_7_len GranvilleLumley.VolterraCert1S0.lagK_7_len rfl rfl GranvilleLumley.VolterraCert1S0.seg_7]
  rw [checkActiveLoop_step_chunk weights14 987 _ GranvilleLumley.VolterraData1S0.b8 _ GranvilleLumley.VolterraCert1S0.lagA_8 _ GranvilleLumley.VolterraCert1S0.lagK_8 _ 378266433493 82869750392 _ 100 1087 461136183885 GranvilleLumley.VolterraData1S0.b8_len GranvilleLumley.VolterraCert1S0.lagA_8_len GranvilleLumley.VolterraCert1S0.lagK_8_len rfl rfl GranvilleLumley.VolterraCert1S0.seg_8]
  rw [checkActiveLoop_step_chunk weights14 1087 _ GranvilleLumley.VolterraData1S1.b9 _ GranvilleLumley.VolterraCert1S1.lagA_9 _ GranvilleLumley.VolterraCert1S1.lagK_9 _ 461136183885 90837591845 _ 100 1187 551973775730 GranvilleLumley.VolterraData1S1.b9_len GranvilleLumley.VolterraCert1S1.lagA_9_len GranvilleLumley.VolterraCert1S1.lagK_9_len rfl rfl GranvilleLumley.VolterraCert1S1.seg_9]
  rw [checkActiveLoop_step_chunk weights14 1187 _ GranvilleLumley.VolterraData1S1.b10 _ GranvilleLumley.VolterraCert1S1.lagA_10 _ GranvilleLumley.VolterraCert1S1.lagK_10 _ 551973775730 91773546865 _ 100 1287 643747322595 GranvilleLumley.VolterraData1S1.b10_len GranvilleLumley.VolterraCert1S1.lagA_10_len GranvilleLumley.VolterraCert1S1.lagK_10_len rfl rfl GranvilleLumley.VolterraCert1S1.seg_10]
  rw [checkActiveLoop_step_chunk weights14 1287 _ GranvilleLumley.VolterraData1S1.b11 _ GranvilleLumley.VolterraCert1S1.lagA_11 _ GranvilleLumley.VolterraCert1S1.lagK_11 _ 643747322595 98795378539 _ 100 1387 742542701134 GranvilleLumley.VolterraData1S1.b11_len GranvilleLumley.VolterraCert1S1.lagA_11_len GranvilleLumley.VolterraCert1S1.lagK_11_len rfl rfl GranvilleLumley.VolterraCert1S1.seg_11]
  rw [checkActiveLoop_step_chunk weights14 1387 _ GranvilleLumley.VolterraData1S1.b12 _ GranvilleLumley.VolterraCert1S1.lagA_12 _ GranvilleLumley.VolterraCert1S1.lagK_12 _ 742542701134 104600946879 _ 100 1487 847143648013 GranvilleLumley.VolterraData1S1.b12_len GranvilleLumley.VolterraCert1S1.lagA_12_len GranvilleLumley.VolterraCert1S1.lagK_12_len rfl rfl GranvilleLumley.VolterraCert1S1.seg_12]
  rw [checkActiveLoop_step_chunk weights14 1487 _ GranvilleLumley.VolterraData1S1.b13 _ GranvilleLumley.VolterraCert1S1.lagA_13 _ GranvilleLumley.VolterraCert1S1.lagK_13 _ 847143648013 111632808001 _ 100 1587 958776456014 GranvilleLumley.VolterraData1S1.b13_len GranvilleLumley.VolterraCert1S1.lagA_13_len GranvilleLumley.VolterraCert1S1.lagK_13_len rfl rfl GranvilleLumley.VolterraCert1S1.seg_13]
  rw [checkActiveLoop_step_chunk weights14 1587 _ GranvilleLumley.VolterraData1S1.b14 _ GranvilleLumley.VolterraCert1S1.lagA_14 _ GranvilleLumley.VolterraCert1S1.lagK_14 _ 958776456014 121039909705 _ 100 1687 1079816365719 GranvilleLumley.VolterraData1S1.b14_len GranvilleLumley.VolterraCert1S1.lagA_14_len GranvilleLumley.VolterraCert1S1.lagK_14_len rfl rfl GranvilleLumley.VolterraCert1S1.seg_14]
  rw [checkActiveLoop_step_chunk weights14 1687 _ GranvilleLumley.VolterraData1S1.b15 _ GranvilleLumley.VolterraCert1S1.lagA_15 _ GranvilleLumley.VolterraCert1S1.lagK_15 _ 1079816365719 129866871992 _ 100 1787 1209683237711 GranvilleLumley.VolterraData1S1.b15_len GranvilleLumley.VolterraCert1S1.lagA_15_len GranvilleLumley.VolterraCert1S1.lagK_15_len rfl rfl GranvilleLumley.VolterraCert1S1.seg_15]
  rw [checkActiveLoop_step_chunk weights14 1787 _ GranvilleLumley.VolterraData1S1.b16 _ GranvilleLumley.VolterraCert1S1.lagA_16 _ GranvilleLumley.VolterraCert1S1.lagK_16 _ 1209683237711 129686974846 _ 100 1887 1339370212557 GranvilleLumley.VolterraData1S1.b16_len GranvilleLumley.VolterraCert1S1.lagA_16_len GranvilleLumley.VolterraCert1S1.lagK_16_len rfl rfl GranvilleLumley.VolterraCert1S1.seg_16]
  rw [checkActiveLoop_step_chunk weights14 1887 _ GranvilleLumley.VolterraData1S1.b17 _ GranvilleLumley.VolterraCert1S1.lagA_17 _ GranvilleLumley.VolterraCert1S1.lagK_17 _ 1339370212557 143325198874 _ 100 1987 1482695411431 GranvilleLumley.VolterraData1S1.b17_len GranvilleLumley.VolterraCert1S1.lagA_17_len GranvilleLumley.VolterraCert1S1.lagK_17_len rfl rfl GranvilleLumley.VolterraCert1S1.seg_17]
  rw [checkActiveLoop_step_chunk weights14 1987 _ GranvilleLumley.VolterraData1S2.b18 _ GranvilleLumley.VolterraCert1S2.lagA_18 _ GranvilleLumley.VolterraCert1S2.lagK_18 _ 1482695411431 147528434339 _ 100 2087 1630223845770 GranvilleLumley.VolterraData1S2.b18_len GranvilleLumley.VolterraCert1S2.lagA_18_len GranvilleLumley.VolterraCert1S2.lagK_18_len rfl rfl GranvilleLumley.VolterraCert1S2.seg_18]
  rw [checkActiveLoop_step_chunk weights14 2087 _ GranvilleLumley.VolterraData1S2.b19 _ GranvilleLumley.VolterraCert1S2.lagA_19 _ GranvilleLumley.VolterraCert1S2.lagK_19 _ 1630223845770 156860980848 _ 100 2187 1787084826618 GranvilleLumley.VolterraData1S2.b19_len GranvilleLumley.VolterraCert1S2.lagA_19_len GranvilleLumley.VolterraCert1S2.lagK_19_len rfl rfl GranvilleLumley.VolterraCert1S2.seg_19]
  rw [checkActiveLoop_step_chunk weights14 2187 _ GranvilleLumley.VolterraData1S2.b20 _ GranvilleLumley.VolterraCert1S2.lagA_20 _ GranvilleLumley.VolterraCert1S2.lagK_20 _ 1787084826618 156757379493 _ 100 2287 1943842206111 GranvilleLumley.VolterraData1S2.b20_len GranvilleLumley.VolterraCert1S2.lagA_20_len GranvilleLumley.VolterraCert1S2.lagK_20_len rfl rfl GranvilleLumley.VolterraCert1S2.seg_20]
  rw [checkActiveLoop_step_chunk weights14 2287 _ GranvilleLumley.VolterraData1S2.b21 _ GranvilleLumley.VolterraCert1S2.lagA_21 _ GranvilleLumley.VolterraCert1S2.lagK_21 _ 1943842206111 150268806688 _ 100 2387 2094111012799 GranvilleLumley.VolterraData1S2.b21_len GranvilleLumley.VolterraCert1S2.lagA_21_len GranvilleLumley.VolterraCert1S2.lagK_21_len rfl rfl GranvilleLumley.VolterraCert1S2.seg_21]
  rw [checkActiveLoop_step_chunk weights14 2387 _ GranvilleLumley.VolterraData1S2.b22 _ GranvilleLumley.VolterraCert1S2.lagA_22 _ GranvilleLumley.VolterraCert1S2.lagK_22 _ 2094111012799 156248845610 _ 100 2487 2250359858409 GranvilleLumley.VolterraData1S2.b22_len GranvilleLumley.VolterraCert1S2.lagA_22_len GranvilleLumley.VolterraCert1S2.lagK_22_len rfl rfl GranvilleLumley.VolterraCert1S2.seg_22]
  rw [checkActiveLoop_step_chunk weights14 2487 _ GranvilleLumley.VolterraData1S2.b23 _ GranvilleLumley.VolterraCert1S2.lagA_23 _ GranvilleLumley.VolterraCert1S2.lagK_23 _ 2250359858409 162988018050 _ 100 2587 2413347876459 GranvilleLumley.VolterraData1S2.b23_len GranvilleLumley.VolterraCert1S2.lagA_23_len GranvilleLumley.VolterraCert1S2.lagK_23_len rfl rfl GranvilleLumley.VolterraCert1S2.seg_23]
  rw [checkActiveLoop_step_chunk weights14 2587 _ GranvilleLumley.VolterraData1S2.b24 _ GranvilleLumley.VolterraCert1S2.lagA_24 _ GranvilleLumley.VolterraCert1S2.lagK_24 _ 2413347876459 166826970882 _ 100 2687 2580174847341 GranvilleLumley.VolterraData1S2.b24_len GranvilleLumley.VolterraCert1S2.lagA_24_len GranvilleLumley.VolterraCert1S2.lagK_24_len rfl rfl GranvilleLumley.VolterraCert1S2.seg_24]
  rw [← List.append_nil GranvilleLumley.VolterraData1S2.b25]
  rw [checkActiveLoop_step_chunk weights14 2687 _ GranvilleLumley.VolterraData1S2.b25 _ GranvilleLumley.VolterraCert1S2.lagA_25 _ GranvilleLumley.VolterraCert1S2.lagK_25 _ 2580174847341 47095717383 _ 27 2714 2627270564724 GranvilleLumley.VolterraData1S2.b25_len GranvilleLumley.VolterraCert1S2.lagA_25_len GranvilleLumley.VolterraCert1S2.lagK_25_len rfl rfl GranvilleLumley.VolterraCert1S2.seg_25]
  exact checkActiveLoop_nil _ _ _ _ _ _


theorem band0_cert_ok :
    checkBand0Rows band0Active 25918517042 526296913043848586696850 = true :=
  checkBand0Rows_of_verify band0Active 25918517042 526296913043848586696850 _ _ _
    verify_band0_eq (by decide +kernel) (by decide +kernel)

theorem band1_cert_ok :
    checkBand1Rows band1Active 2627270564724 1638598823950491024628701782940096264650223894460509651639029134868959 1638598823950491024628701782940096264650223894460509651639029134868959 = true :=
  checkBand1Rows_of_verify band1Active 2627270564724
    1638598823950491024628701782940096264650223894460509651639029134868959
    1638598823950491024628701782940096264650223894460509651639029134868959 _ _
    verify_band1_eq (by decide +kernel) (by decide +kernel) (by decide +kernel)

end GranvilleLumley.VolterraCert
