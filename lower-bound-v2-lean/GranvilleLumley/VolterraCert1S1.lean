module

public import GranvilleLumley.VolterraCore
public import GranvilleLumley.VolterraData1S0
public import GranvilleLumley.VolterraData1S1

public section

namespace GranvilleLumley.VolterraCert1S1

open GranvilleLumley.VolterraCore

@[expose] def lagA_9 : List (List Int) := (GranvilleLumley.VolterraData1S0.b7.drop 13) ++ (GranvilleLumley.VolterraData1S0.b8.take 13)
@[expose] def lagK_9 : List (List Int) := (GranvilleLumley.VolterraData1S0.b3.drop 54) ++ (GranvilleLumley.VolterraData1S0.b4.take 54)
theorem lagA_9_len : lagA_9.length = 100 := by unfold lagA_9; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b7_len, GranvilleLumley.VolterraData1S0.b8_len]; decide
theorem lagK_9_len : lagK_9.length = 100 := by unfold lagK_9; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b3_len, GranvilleLumley.VolterraData1S0.b4_len]; decide
theorem seg_9 :
    checkActiveLoop weights14 1087 [Int.ofNat 446621608946835330562928, Int.negSucc 379590553320363035968, Int.negSucc 257619084018736938, Int.ofNat 2237953058461728, Int.negSucc 4289400172439, Int.ofNat 6960620481, Int.negSucc 11141525, Int.ofNat 18419, Int.negSucc 31, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S1.b9 lagA_9 lagK_9 0 =
    some (90837591845, [Int.ofNat 415914580865805649850822, Int.negSucc 219636300325117625780, Int.ofNat 883521504202924926, Int.negSucc 162174430097502, Int.negSucc 1617248938530, Int.ofNat 4457430791, Int.negSucc 9201380, Int.ofNat 17826, Int.negSucc 34, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_10 : List (List Int) := (GranvilleLumley.VolterraData1S0.b8.drop 13) ++ (GranvilleLumley.VolterraData1S1.b9.take 13)
@[expose] def lagK_10 : List (List Int) := (GranvilleLumley.VolterraData1S0.b4.drop 54) ++ (GranvilleLumley.VolterraData1S0.b5.take 54)
theorem lagA_10_len : lagA_10.length = 100 := by unfold lagA_10; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b8_len, GranvilleLumley.VolterraData1S1.b9_len]; decide
theorem lagK_10_len : lagK_10.length = 100 := by unfold lagK_10; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b4_len, GranvilleLumley.VolterraData1S0.b5_len]; decide
theorem seg_10 :
    checkActiveLoop weights14 1187 [Int.ofNat 415914580865805649850822, Int.negSucc 219636300325117625780, Int.ofNat 883521504202924926, Int.negSucc 162174430097502, Int.negSucc 1617248938530, Int.ofNat 4457430791, Int.negSucc 9201380, Int.ofNat 17826, Int.negSucc 34, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S1.b10 lagA_10 lagK_10 0 =
    some (91773546865, [Int.ofNat 402498522651239684553410, Int.negSucc 52747636302839586470, Int.ofNat 734796188391369801, Int.negSucc 2197053977617549, Int.ofNat 3466251461407, Int.negSucc 6320704451, Int.ofNat 14724788, Int.negSucc 41285, Int.ofNat 130, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_11 : List (List Int) := (GranvilleLumley.VolterraData1S1.b9.drop 13) ++ (GranvilleLumley.VolterraData1S1.b10.take 13)
@[expose] def lagK_11 : List (List Int) := (GranvilleLumley.VolterraData1S0.b5.drop 54) ++ (GranvilleLumley.VolterraData1S0.b6.take 54)
theorem lagA_11_len : lagA_11.length = 100 := by unfold lagA_11; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b9_len, GranvilleLumley.VolterraData1S1.b10_len]; decide
theorem lagK_11_len : lagK_11.length = 100 := by unfold lagK_11; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b5_len, GranvilleLumley.VolterraData1S0.b6_len]; decide
theorem seg_11 :
    checkActiveLoop weights14 1287 [Int.ofNat 402498522651239684553410, Int.negSucc 52747636302839586470, Int.ofNat 734796188391369801, Int.negSucc 2197053977617549, Int.ofNat 3466251461407, Int.negSucc 6320704451, Int.ofNat 14724788, Int.negSucc 41285, Int.ofNat 130, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S1.b11 lagA_11 lagK_11 0 =
    some (98795378539, [Int.ofNat 402672625468132101152977, Int.ofNat 39825968323152731730, Int.ofNat 239390147863918567, Int.negSucc 1216904583750891, Int.ofNat 1735392382591, Int.negSucc 2089514859, Int.ofNat 2710870, Int.negSucc 4314, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_12 : List (List Int) := (GranvilleLumley.VolterraData1S1.b10.drop 13) ++ (GranvilleLumley.VolterraData1S1.b11.take 13)
@[expose] def lagK_12 : List (List Int) := (GranvilleLumley.VolterraData1S0.b6.drop 54) ++ (GranvilleLumley.VolterraData1S0.b7.take 54)
theorem lagA_12_len : lagA_12.length = 100 := by unfold lagA_12; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b10_len, GranvilleLumley.VolterraData1S1.b11_len]; decide
theorem lagK_12_len : lagK_12.length = 100 := by unfold lagK_12; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b6_len, GranvilleLumley.VolterraData1S0.b7_len]; decide
theorem seg_12 :
    checkActiveLoop weights14 1387 [Int.ofNat 402672625468132101152977, Int.ofNat 39825968323152731730, Int.ofNat 239390147863918567, Int.negSucc 1216904583750891, Int.ofNat 1735392382591, Int.negSucc 2089514859, Int.ofNat 2710870, Int.negSucc 4314, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S1.b12 lagA_12 lagK_12 0 =
    some (104600946879, [Int.ofNat 407987394973214599302472, Int.ofNat 57267591855124565351, Int.negSucc 36467809119674688, Int.negSucc 605070380366446, Int.ofNat 1892940670345, Int.negSucc 3703987906, Int.ofNat 6829285, Int.negSucc 13495, Int.ofNat 30, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_13 : List (List Int) := (GranvilleLumley.VolterraData1S1.b11.drop 13) ++ (GranvilleLumley.VolterraData1S1.b12.take 13)
@[expose] def lagK_13 : List (List Int) := (GranvilleLumley.VolterraData1S0.b7.drop 54) ++ (GranvilleLumley.VolterraData1S0.b8.take 54)
theorem lagA_13_len : lagA_13.length = 100 := by unfold lagA_13; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b11_len, GranvilleLumley.VolterraData1S1.b12_len]; decide
theorem lagK_13_len : lagK_13.length = 100 := by unfold lagK_13; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b7_len, GranvilleLumley.VolterraData1S0.b8_len]; decide
theorem seg_13 :
    checkActiveLoop weights14 1487 [Int.ofNat 407987394973214599302472, Int.ofNat 57267591855124565351, Int.negSucc 36467809119674688, Int.negSucc 605070380366446, Int.ofNat 1892940670345, Int.negSucc 3703987906, Int.ofNat 6829285, Int.negSucc 13495, Int.ofNat 30, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S1.b13 lagA_13 lagK_13 0 =
    some (111632808001, [Int.ofNat 412902379477815379121355, Int.ofNat 37875706337276891530, Int.negSucc 133406646645418396, Int.negSucc 116721299734447, Int.ofNat 737662427643, Int.negSucc 1371407837, Int.ofNat 2082497, Int.negSucc 3099, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_14 : List (List Int) := (GranvilleLumley.VolterraData1S1.b12.drop 13) ++ (GranvilleLumley.VolterraData1S1.b13.take 13)
@[expose] def lagK_14 : List (List Int) := (GranvilleLumley.VolterraData1S0.b8.drop 54) ++ (GranvilleLumley.VolterraData1S1.b9.take 54)
theorem lagA_14_len : lagA_14.length = 100 := by unfold lagA_14; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b12_len, GranvilleLumley.VolterraData1S1.b13_len]; decide
theorem lagK_14_len : lagK_14.length = 100 := by unfold lagK_14; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S0.b8_len, GranvilleLumley.VolterraData1S1.b9_len]; decide
theorem seg_14 :
    checkActiveLoop weights14 1587 [Int.ofNat 412902379477815379121355, Int.ofNat 37875706337276891530, Int.negSucc 133406646645418396, Int.negSucc 116721299734447, Int.ofNat 737662427643, Int.negSucc 1371407837, Int.ofNat 2082497, Int.negSucc 3099, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S1.b14 lagA_14 lagK_14 0 =
    some (121039909705, [Int.ofNat 415322400762027368221906, Int.ofNat 11370390667670773184, Int.negSucc 109313993972208908, Int.ofNat 228781616471200, Int.ofNat 11440464371, Int.negSucc 560207064, Int.ofNat 1388273, Int.negSucc 2694, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_15 : List (List Int) := (GranvilleLumley.VolterraData1S1.b13.drop 13) ++ (GranvilleLumley.VolterraData1S1.b14.take 13)
@[expose] def lagK_15 : List (List Int) := (GranvilleLumley.VolterraData1S1.b9.drop 54) ++ (GranvilleLumley.VolterraData1S1.b10.take 54)
theorem lagA_15_len : lagA_15.length = 100 := by unfold lagA_15; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b13_len, GranvilleLumley.VolterraData1S1.b14_len]; decide
theorem lagK_15_len : lagK_15.length = 100 := by unfold lagK_15; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b9_len, GranvilleLumley.VolterraData1S1.b10_len]; decide
theorem seg_15 :
    checkActiveLoop weights14 1687 [Int.ofNat 415322400762027368221906, Int.ofNat 11370390667670773184, Int.negSucc 109313993972208908, Int.ofNat 228781616471200, Int.ofNat 11440464371, Int.negSucc 560207064, Int.ofNat 1388273, Int.negSucc 2694, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S1.b15 lagA_15 lagK_15 0 =
    some (129866871992, [Int.ofNat 415591784539440587720544, Int.negSucc 3795554733729958472, Int.negSucc 43965589082071582, Int.ofNat 197857611766642, Int.negSucc 128631291719, Int.negSucc 97902713, Int.ofNat 376220, Int.negSucc 692, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_16 : List (List Int) := (GranvilleLumley.VolterraData1S1.b14.drop 13) ++ (GranvilleLumley.VolterraData1S1.b15.take 13)
@[expose] def lagK_16 : List (List Int) := (GranvilleLumley.VolterraData1S1.b10.drop 54) ++ (GranvilleLumley.VolterraData1S1.b11.take 54)
theorem lagA_16_len : lagA_16.length = 100 := by unfold lagA_16; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b14_len, GranvilleLumley.VolterraData1S1.b15_len]; decide
theorem lagK_16_len : lagK_16.length = 100 := by unfold lagK_16; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b10_len, GranvilleLumley.VolterraData1S1.b11_len]; decide
theorem seg_16 :
    checkActiveLoop weights14 1787 [Int.ofNat 415591784539440587720544, Int.negSucc 3795554733729958472, Int.negSucc 43965589082071582, Int.ofNat 197857611766642, Int.negSucc 128631291719, Int.negSucc 97902713, Int.ofNat 376220, Int.negSucc 692, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S1.b16 lagA_16 lagK_16 0 =
    some (129686974846, [Int.ofNat 414953542519577199030603, Int.negSucc 7411658096745680970, Int.ofNat 2152297655415519, Int.ofNat 93262596089925, Int.negSucc 277674604535, Int.ofNat 366104770, Int.negSucc 394104, Int.ofNat 456, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_17 : List (List Int) := (GranvilleLumley.VolterraData1S1.b15.drop 13) ++ (GranvilleLumley.VolterraData1S1.b16.take 13)
@[expose] def lagK_17 : List (List Int) := (GranvilleLumley.VolterraData1S1.b11.drop 54) ++ (GranvilleLumley.VolterraData1S1.b12.take 54)
theorem lagA_17_len : lagA_17.length = 100 := by unfold lagA_17; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b15_len, GranvilleLumley.VolterraData1S1.b16_len]; decide
theorem lagK_17_len : lagK_17.length = 100 := by unfold lagK_17; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b11_len, GranvilleLumley.VolterraData1S1.b12_len]; decide
theorem seg_17 :
    checkActiveLoop weights14 1887 [Int.ofNat 414953542519577199030603, Int.negSucc 7411658096745680970, Int.ofNat 2152297655415519, Int.ofNat 93262596089925, Int.negSucc 277674604535, Int.ofNat 366104770, Int.negSucc 394104, Int.ofNat 456, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S1.b17 lagA_17 lagK_17 0 =
    some (143325198874, [Int.ofNat 414302701509579153793198, Int.negSucc 5131879994089786066, Int.ofNat 16620595071359957, Int.ofNat 12214408571829, Int.negSucc 141391505788, Int.ofNat 198371595, Int.negSucc 196174, Int.ofNat 176, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

end GranvilleLumley.VolterraCert1S1
