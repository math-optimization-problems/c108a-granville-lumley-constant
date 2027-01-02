module

public import GranvilleLumley.VolterraCore
public import GranvilleLumley.VolterraData1S0

public section

namespace GranvilleLumley.VolterraCert1S0

open GranvilleLumley.VolterraCore

@[expose] def lagA_0 : List (List Int) := List.replicate 100 (initRow 14 scale80)
@[expose] def lagK_0 : List (List Int) := List.replicate 100 (zeroRow 15)
theorem lagA_0_len : lagA_0.length = 100 := by unfold lagA_0; simp only [List.length_replicate]
theorem lagK_0_len : lagK_0.length = 100 := by unfold lagK_0; simp only [List.length_replicate]
theorem seg_0 :
    checkActiveLoop weights14 187 (initRow 14 scale80)
      GranvilleLumley.VolterraData1S0.b0 lagA_0 lagK_0 0 =
    some (20047539135, [Int.ofNat 695273556109688553294940, Int.negSucc 4227013355295906205265, Int.ofNat 7389883488279556303, Int.negSucc 17225835637015282, Int.ofNat 45172645901264, Int.negSucc 126357051471, Int.ofNat 368173227, Int.negSucc 1103415, Int.ofNat 3376, Int.negSucc 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_1 : List (List Int) := List.replicate 87 (initRow 14 scale80) ++ (GranvilleLumley.VolterraData1S0.b0.take 13)
@[expose] def lagK_1 : List (List Int) := List.replicate 100 (zeroRow 15)
theorem lagA_1_len : lagA_1.length = 100 := by unfold lagA_1; simp only [List.length_append, List.length_replicate, List.length_take, GranvilleLumley.VolterraData1S0.b0_len]; decide
theorem lagK_1_len : lagK_1.length = 100 := by unfold lagK_1; simp only [List.length_replicate]
theorem seg_1 :
    checkActiveLoop weights14 287 [Int.ofNat 695273556109688553294940, Int.negSucc 4227013355295906205265, Int.ofNat 7389883488279556303, Int.negSucc 17225835637015282, Int.ofNat 45172645901264, Int.negSucc 126357051471, Int.ofNat 368173227, Int.negSucc 1103415, Int.ofNat 3376, Int.negSucc 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S0.b1 lagA_1 lagK_1 0 =
    some (27422606640, [Int.ofNat 333975894996248599699825, Int.negSucc 2937137870566273292784, Int.ofNat 11673759053410299945, Int.negSucc 33343132599919018, Int.ofNat 97904472030084, Int.negSucc 302765876003, Int.ofNat 988162420, Int.negSucc 3395018, Int.ofNat 12221, Int.negSucc 45, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_2 : List (List Int) := (GranvilleLumley.VolterraData1S0.b0.drop 13) ++ (GranvilleLumley.VolterraData1S0.b1.take 13)
@[expose] def lagK_2 : List (List Int) := List.replicate 100 (zeroRow 15)
theorem lagA_2_len : lagA_2.length = 100 := by unfold lagA_2; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b0_len, GranvilleLumley.VolterraData1S0.b1_len]; decide
theorem lagK_2_len : lagK_2.length = 100 := by unfold lagK_2; simp only [List.length_replicate]
theorem seg_2 :
    checkActiveLoop weights14 387 [Int.ofNat 333975894996248599699825, Int.negSucc 2937137870566273292784, Int.ofNat 11673759053410299945, Int.negSucc 33343132599919018, Int.ofNat 97904472030084, Int.negSucc 302765876003, Int.ofNat 988162420, Int.negSucc 3395018, Int.ofNat 12221, Int.negSucc 45, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S0.b2 lagA_2 lagK_2 0 =
    some (36855298714, [Int.ofNat 131157137292182823643983, Int.negSucc 1320030190556436956476, Int.ofNat 5517757568407048958, Int.negSucc 12206289159739190, Int.ofNat 26591629760971, Int.negSucc 59333628935, Int.ofNat 136434588, Int.negSucc 323511, Int.ofNat 790, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_3 : List (List Int) := (GranvilleLumley.VolterraData1S0.b1.drop 13) ++ (GranvilleLumley.VolterraData1S0.b2.take 13)
@[expose] def lagK_3 : List (List Int) := List.replicate 59 (zeroRow 15) ++ List.replicate 41 (initRow 14 scale80)
theorem lagA_3_len : lagA_3.length = 100 := by unfold lagA_3; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b1_len, GranvilleLumley.VolterraData1S0.b2_len]; decide
theorem lagK_3_len : lagK_3.length = 100 := by unfold lagK_3; simp only [List.length_append, List.length_replicate]
theorem seg_3 :
    checkActiveLoop weights14 487 [Int.ofNat 131157137292182823643983, Int.negSucc 1320030190556436956476, Int.ofNat 5517757568407048958, Int.negSucc 12206289159739190, Int.ofNat 26591629760971, Int.negSucc 59333628935, Int.ofNat 136434588, Int.negSucc 323511, Int.ofNat 790, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S0.b3 lagA_3 lagK_3 0 =
    some (43470788790, [Int.ofNat 129700882980966997901820, Int.ofNat 1555000713510438709715, Int.ofNat 934048762271952552, Int.negSucc 7016209443318395, Int.ofNat 21233848062564, Int.negSucc 56459546233, Int.ofNat 147520472, Int.negSucc 393629, Int.ofNat 1092, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_4 : List (List Int) := (GranvilleLumley.VolterraData1S0.b2.drop 13) ++ (GranvilleLumley.VolterraData1S0.b3.take 13)
@[expose] def lagK_4 : List (List Int) := List.replicate 100 (initRow 14 scale80)
theorem lagA_4_len : lagA_4.length = 100 := by unfold lagA_4; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b2_len, GranvilleLumley.VolterraData1S0.b3_len]; decide
theorem lagK_4_len : lagK_4.length = 100 := by unfold lagK_4; simp only [List.length_replicate]
theorem seg_4 :
    checkActiveLoop weights14 587 [Int.ofNat 129700882980966997901820, Int.ofNat 1555000713510438709715, Int.ofNat 934048762271952552, Int.negSucc 7016209443318395, Int.ofNat 21233848062564, Int.negSucc 56459546233, Int.ofNat 147520472, Int.negSucc 393629, Int.ofNat 1092, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S0.b4 lagA_4 lagK_4 0 =
    some (51182891903, [Int.ofNat 289200658762524359305893, Int.ofNat 1594785208302709267320, Int.negSucc 300476409197913350, Int.negSucc 2170299249849902, Int.ofNat 6351679587508, Int.negSucc 14129486755, Int.ofNat 29250915, Int.negSucc 59537, Int.ofNat 122, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_5 : List (List Int) := (GranvilleLumley.VolterraData1S0.b3.drop 13) ++ (GranvilleLumley.VolterraData1S0.b4.take 13)
@[expose] def lagK_5 : List (List Int) := List.replicate 46 (initRow 14 scale80) ++ (GranvilleLumley.VolterraData1S0.b0.take 54)
theorem lagA_5_len : lagA_5.length = 100 := by unfold lagA_5; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b3_len, GranvilleLumley.VolterraData1S0.b4_len]; decide
theorem lagK_5_len : lagK_5.length = 100 := by unfold lagK_5; simp only [List.length_append, List.length_replicate, List.length_take, GranvilleLumley.VolterraData1S0.b0_len]; decide
theorem seg_5 :
    checkActiveLoop weights14 687 [Int.ofNat 289200658762524359305893, Int.ofNat 1594785208302709267320, Int.negSucc 300476409197913350, Int.negSucc 2170299249849902, Int.ofNat 6351679587508, Int.negSucc 14129486755, Int.ofNat 29250915, Int.negSucc 59537, Int.ofNat 122, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S0.b5 lagA_5 lagK_5 0 =
    some (59362072146, [Int.ofNat 429256255853840661431348, Int.ofNat 963362940528323672668, Int.negSucc 4819631981519108385, Int.ofNat 8249637036288558, Int.negSucc 15234721871117, Int.ofNat 34128295918, Int.negSucc 90768738, Int.ofNat 269469, Int.negSucc 851, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_6 : List (List Int) := (GranvilleLumley.VolterraData1S0.b4.drop 13) ++ (GranvilleLumley.VolterraData1S0.b5.take 13)
@[expose] def lagK_6 : List (List Int) := (GranvilleLumley.VolterraData1S0.b0.drop 54) ++ (GranvilleLumley.VolterraData1S0.b1.take 54)
theorem lagA_6_len : lagA_6.length = 100 := by unfold lagA_6; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b4_len, GranvilleLumley.VolterraData1S0.b5_len]; decide
theorem lagK_6_len : lagK_6.length = 100 := by unfold lagK_6; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b0_len, GranvilleLumley.VolterraData1S0.b1_len]; decide
theorem seg_6 :
    checkActiveLoop weights14 787 [Int.ofNat 429256255853840661431348, Int.ofNat 963362940528323672668, Int.negSucc 4819631981519108385, Int.ofNat 8249637036288558, Int.negSucc 15234721871117, Int.ofNat 34128295918, Int.negSucc 90768738, Int.ofNat 269469, Int.negSucc 851, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S0.b6 lagA_6 lagK_6 0 =
    some (66373701823, [Int.ofNat 484393433045445081184289, Int.ofNat 198992933824655981591, Int.negSucc 3013873280539634341, Int.ofNat 4377592281576212, Int.negSucc 6073051498484, Int.ofNat 9346628612, Int.negSucc 16535586, Int.ofNat 33098, Int.negSucc 71, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_7 : List (List Int) := (GranvilleLumley.VolterraData1S0.b5.drop 13) ++ (GranvilleLumley.VolterraData1S0.b6.take 13)
@[expose] def lagK_7 : List (List Int) := (GranvilleLumley.VolterraData1S0.b1.drop 54) ++ (GranvilleLumley.VolterraData1S0.b2.take 54)
theorem lagA_7_len : lagA_7.length = 100 := by unfold lagA_7; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b5_len, GranvilleLumley.VolterraData1S0.b6_len]; decide
theorem lagK_7_len : lagK_7.length = 100 := by unfold lagK_7; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b1_len, GranvilleLumley.VolterraData1S0.b2_len]; decide
theorem seg_7 :
    checkActiveLoop weights14 887 [Int.ofNat 484393433045445081184289, Int.ofNat 198992933824655981591, Int.negSucc 3013873280539634341, Int.ofNat 4377592281576212, Int.negSucc 6073051498484, Int.ofNat 9346628612, Int.negSucc 16535586, Int.ofNat 33098, Int.negSucc 71, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S0.b7 lagA_7 lagK_7 0 =
    some (73551534342, [Int.ofNat 479254599964119480585129, Int.negSucc 239460659739709825131, Int.negSucc 1277722849915354440, Int.ofNat 4961619828647969, Int.negSucc 10415364431316, Int.ofNat 20460767724, Int.negSucc 41810032, Int.ofNat 91404, Int.negSucc 213, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_8 : List (List Int) := (GranvilleLumley.VolterraData1S0.b6.drop 13) ++ (GranvilleLumley.VolterraData1S0.b7.take 13)
@[expose] def lagK_8 : List (List Int) := (GranvilleLumley.VolterraData1S0.b2.drop 54) ++ (GranvilleLumley.VolterraData1S0.b3.take 54)
theorem lagA_8_len : lagA_8.length = 100 := by unfold lagA_8; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b6_len, GranvilleLumley.VolterraData1S0.b7_len]; decide
theorem lagK_8_len : lagK_8.length = 100 := by unfold lagK_8; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b2_len, GranvilleLumley.VolterraData1S0.b3_len]; decide
theorem seg_8 :
    checkActiveLoop weights14 987 [Int.ofNat 479254599964119480585129, Int.negSucc 239460659739709825131, Int.negSucc 1277722849915354440, Int.ofNat 4961619828647969, Int.negSucc 10415364431316, Int.ofNat 20460767724, Int.negSucc 41810032, Int.ofNat 91404, Int.negSucc 213, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S0.b8 lagA_8 lagK_8 0 =
    some (82869750392, [Int.ofNat 446621608946835330562928, Int.negSucc 379590553320363035968, Int.negSucc 257619084018736938, Int.ofNat 2237953058461728, Int.negSucc 4289400172439, Int.ofNat 6960620481, Int.negSucc 11141525, Int.ofNat 18419, Int.negSucc 31, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

end GranvilleLumley.VolterraCert1S0
