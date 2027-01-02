module

public import GranvilleLumley.VolterraCore
public import GranvilleLumley.VolterraData0S0
public import GranvilleLumley.VolterraData0S1

public section

namespace GranvilleLumley.VolterraCert0S1

open GranvilleLumley.VolterraCore

@[expose] def lagA_9 : List (List Int) := List.replicate 7 (initRow 6 scale80) ++ (GranvilleLumley.VolterraData0S0.b0.take 193)
@[expose] def lagK_9 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_9_len : lagA_9.length = 200 := by unfold lagA_9; simp only [List.length_append, List.length_replicate, List.length_take, GranvilleLumley.VolterraData0S0.b0_len]; decide
theorem lagK_9_len : lagK_9.length = 200 := by unfold lagK_9; simp only [List.length_replicate]
theorem seg_9 :
    checkActiveLoop weights6 3607 [Int.ofNat 373641357327088684325926, Int.negSucc 335253971052309809956, Int.ofNat 46485575575750112, Int.negSucc 8594116394111, Int.ofNat 1787461812, Int.negSucc 396552, Int.ofNat 92]
      GranvilleLumley.VolterraData0S1.b9 lagA_9 lagK_9 0 =
    some (608664037, [Int.ofNat 311569434681847479919787, Int.negSucc 285562177139790129231, Int.ofNat 116963671780521740, Int.negSucc 33735706792145, Int.ofNat 9961551695, Int.negSucc 3088465, Int.ofNat 1008]) := by
  decide +kernel

@[expose] def lagA_10 : List (List Int) := (GranvilleLumley.VolterraData0S0.b0.drop 193) ++ (GranvilleLumley.VolterraData0S0.b1.take 193)
@[expose] def lagK_10 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_10_len : lagA_10.length = 200 := by unfold lagA_10; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b0_len, GranvilleLumley.VolterraData0S0.b1_len]; decide
theorem lagK_10_len : lagK_10.length = 200 := by unfold lagK_10; simp only [List.length_replicate]
theorem seg_10 :
    checkActiveLoop weights6 3807 [Int.ofNat 311569434681847479919787, Int.negSucc 285562177139790129231, Int.ofNat 116963671780521740, Int.negSucc 33735706792145, Int.ofNat 9961551695, Int.negSucc 3088465, Int.ofNat 1008]
      GranvilleLumley.VolterraData0S1.b10 lagA_10 lagK_10 0 =
    some (586244072, [Int.ofNat 258880671024467415960156, Int.negSucc 242529139177142296060, Int.ofNat 98888013856044326, Int.negSucc 26857935730087, Int.ofNat 7393323894, Int.negSucc 2121743, Int.ofNat 637]) := by
  decide +kernel

@[expose] def lagA_11 : List (List Int) := (GranvilleLumley.VolterraData0S0.b1.drop 193) ++ (GranvilleLumley.VolterraData0S0.b2.take 193)
@[expose] def lagK_11 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_11_len : lagA_11.length = 200 := by unfold lagA_11; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b1_len, GranvilleLumley.VolterraData0S0.b2_len]; decide
theorem lagK_11_len : lagK_11.length = 200 := by unfold lagK_11; simp only [List.length_replicate]
theorem seg_11 :
    checkActiveLoop weights6 4007 [Int.ofNat 258880671024467415960156, Int.negSucc 242529139177142296060, Int.ofNat 98888013856044326, Int.negSucc 26857935730087, Int.ofNat 7393323894, Int.negSucc 2121743, Int.ofNat 637]
      GranvilleLumley.VolterraData0S1.b11 lagA_11 lagK_11 0 =
    some (575427907, [Int.ofNat 214126688984168828109599, Int.negSucc 205976133785000455554, Int.ofNat 84391963353967489, Int.negSucc 21700183073672, Int.ofNat 5604340704, Int.negSucc 1499859, Int.ofNat 418]) := by
  decide +kernel

@[expose] def lagA_12 : List (List Int) := (GranvilleLumley.VolterraData0S0.b2.drop 193) ++ (GranvilleLumley.VolterraData0S0.b3.take 193)
@[expose] def lagK_12 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_12_len : lagA_12.length = 200 := by unfold lagA_12; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b2_len, GranvilleLumley.VolterraData0S0.b3_len]; decide
theorem lagK_12_len : lagK_12.length = 200 := by unfold lagK_12; simp only [List.length_replicate]
theorem seg_12 :
    checkActiveLoop weights6 4207 [Int.ofNat 214126688984168828109599, Int.negSucc 205976133785000455554, Int.ofNat 84391963353967489, Int.negSucc 21700183073672, Int.ofNat 5604340704, Int.negSucc 1499859, Int.ofNat 418]
      GranvilleLumley.VolterraData0S1.b12 lagA_12 lagK_12 0 =
    some (577341265, [Int.ofNat 176142051560547093363004, Int.negSucc 174655279066902330872, Int.ofNat 72606179316737990, Int.negSucc 17755997223942, Int.ofNat 4324900941, Int.negSucc 1085951, Int.ofNat 283]) := by
  decide +kernel

@[expose] def lagA_13 : List (List Int) := (GranvilleLumley.VolterraData0S0.b3.drop 193) ++ (GranvilleLumley.VolterraData0S0.b4.take 193)
@[expose] def lagK_13 : List (List Int) := List.replicate 84 (zeroRow 7) ++ List.replicate 116 (initRow 6 scale80)
theorem lagA_13_len : lagA_13.length = 200 := by unfold lagA_13; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b3_len, GranvilleLumley.VolterraData0S0.b4_len]; decide
theorem lagK_13_len : lagK_13.length = 200 := by unfold lagK_13; simp only [List.length_append, List.length_replicate]
theorem seg_13 :
    checkActiveLoop weights6 4407 [Int.ofNat 176142051560547093363004, Int.negSucc 174655279066902330872, Int.ofNat 72606179316737990, Int.negSucc 17755997223942, Int.ofNat 4324900941, Int.negSucc 1085951, Int.ofNat 283]
      GranvilleLumley.VolterraData0S1.b13 lagA_13 lagK_13 0 =
    some (585448997, [Int.ofNat 174546757246849558379799, Int.ofNat 114854304296975008965, Int.ofNat 34418060335090991, Int.negSucc 10565283142334, Int.ofNat 2717794266, Int.negSucc 685856, Int.ofNat 175]) := by
  decide +kernel

@[expose] def lagA_14 : List (List Int) := (GranvilleLumley.VolterraData0S0.b4.drop 193) ++ (GranvilleLumley.VolterraData0S0.b5.take 193)
@[expose] def lagK_14 : List (List Int) := List.replicate 200 (initRow 6 scale80)
theorem lagA_14_len : lagA_14.length = 200 := by unfold lagA_14; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b4_len, GranvilleLumley.VolterraData0S0.b5_len]; decide
theorem lagK_14_len : lagK_14.length = 200 := by unfold lagK_14; simp only [List.length_replicate]
theorem seg_14 :
    checkActiveLoop weights6 4607 [Int.ofNat 174546757246849558379799, Int.ofNat 114854304296975008965, Int.ofNat 34418060335090991, Int.negSucc 10565283142334, Int.ofNat 2717794266, Int.negSucc 685856, Int.ofNat 175]
      GranvilleLumley.VolterraData0S1.b14 lagA_14 lagK_14 0 =
    some (620694776, [Int.ofNat 198813957898155631345056, Int.ofNat 127435493797468001118, Int.ofNat 28680206958846965, Int.negSucc 8639738998450, Int.ofNat 2125424578, Int.negSucc 509276, Int.ofNat 123]) := by
  decide +kernel

@[expose] def lagA_15 : List (List Int) := (GranvilleLumley.VolterraData0S0.b5.drop 193) ++ (GranvilleLumley.VolterraData0S0.b6.take 193)
@[expose] def lagK_15 : List (List Int) := List.replicate 200 (initRow 6 scale80)
theorem lagA_15_len : lagA_15.length = 200 := by unfold lagA_15; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b5_len, GranvilleLumley.VolterraData0S0.b6_len]; decide
theorem lagK_15_len : lagK_15.length = 200 := by unfold lagK_15; simp only [List.length_replicate]
theorem seg_15 :
    checkActiveLoop weights6 4807 [Int.ofNat 198813957898155631345056, Int.ofNat 127435493797468001118, Int.ofNat 28680206958846965, Int.negSucc 8639738998450, Int.ofNat 2125424578, Int.negSucc 509276, Int.ofNat 123]
      GranvilleLumley.VolterraData0S1.b15 lagA_15 lagK_15 0 =
    some (614199982, [Int.ofNat 225382392230776501368652, Int.ofNat 137934970404265550290, Int.ofNat 23968482250539230, Int.negSucc 7125013738588, Int.ofNat 1682201709, Int.negSucc 384127, Int.ofNat 88]) := by
  decide +kernel

@[expose] def lagA_16 : List (List Int) := (GranvilleLumley.VolterraData0S0.b6.drop 193) ++ (GranvilleLumley.VolterraData0S0.b7.take 193)
@[expose] def lagK_16 : List (List Int) := List.replicate 200 (initRow 6 scale80)
theorem lagA_16_len : lagA_16.length = 200 := by unfold lagA_16; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b6_len, GranvilleLumley.VolterraData0S0.b7_len]; decide
theorem lagK_16_len : lagK_16.length = 200 := by unfold lagK_16; simp only [List.length_replicate]
theorem seg_16 :
    checkActiveLoop weights6 5007 [Int.ofNat 225382392230776501368652, Int.ofNat 137934970404265550290, Int.ofNat 23968482250539230, Int.negSucc 7125013738588, Int.ofNat 1682201709, Int.negSucc 384127, Int.ofNat 88]
      GranvilleLumley.VolterraData0S1.b16 lagA_16 lagK_16 0 =
    some (656062897, [Int.ofNat 253873699474167193929396, Int.ofNat 146718279313399400639, Int.ofNat 20068454412774017, Int.negSucc 5919891137816, Int.ofNat 1345635109, Int.negSucc 293769, Int.ofNat 64]) := by
  decide +kernel

@[expose] def lagA_17 : List (List Int) := (GranvilleLumley.VolterraData0S0.b7.drop 193) ++ (GranvilleLumley.VolterraData0S0.b8.take 193)
@[expose] def lagK_17 : List (List Int) := List.replicate 200 (initRow 6 scale80)
theorem lagA_17_len : lagA_17.length = 200 := by unfold lagA_17; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b7_len, GranvilleLumley.VolterraData0S0.b8_len]; decide
theorem lagK_17_len : lagK_17.length = 200 := by unfold lagK_17; simp only [List.length_replicate]
theorem seg_17 :
    checkActiveLoop weights6 5207 [Int.ofNat 253873699474167193929396, Int.ofNat 146718279313399400639, Int.ofNat 20068454412774017, Int.negSucc 5919891137816, Int.ofNat 1345635109, Int.negSucc 293769, Int.ofNat 64]
      GranvilleLumley.VolterraData0S1.b17 lagA_17 lagK_17 0 =
    some (682922653, [Int.ofNat 283974797322173847168855, Int.ofNat 154076101321659418295, Int.ofNat 16817418940158001, Int.negSucc 4951376049919, Int.ofNat 1086685554, Int.negSucc 227456, Int.ofNat 47]) := by
  decide +kernel

end GranvilleLumley.VolterraCert0S1
