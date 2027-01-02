module

public import GranvilleLumley.VolterraCore
public import GranvilleLumley.VolterraData0S0
public import GranvilleLumley.VolterraData0S1
public import GranvilleLumley.VolterraData0S2

public section

namespace GranvilleLumley.VolterraCert0S2

open GranvilleLumley.VolterraCore

@[expose] def lagA_18 : List (List Int) := (GranvilleLumley.VolterraData0S0.b8.drop 193) ++ (GranvilleLumley.VolterraData0S1.b9.take 193)
@[expose] def lagK_18 : List (List Int) := List.replicate 200 (initRow 6 scale80)
theorem lagA_18_len : lagA_18.length = 200 := by unfold lagA_18; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b8_len, GranvilleLumley.VolterraData0S1.b9_len]; decide
theorem lagK_18_len : lagK_18.length = 200 := by unfold lagK_18; simp only [List.length_replicate]
theorem seg_18 :
    checkActiveLoop weights6 5407 [Int.ofNat 283974797322173847168855, Int.ofNat 154076101321659418295, Int.ofNat 16817418940158001, Int.negSucc 4951376049919, Int.ofNat 1086685554, Int.negSucc 227456, Int.ofNat 47]
      GranvilleLumley.VolterraData0S2.b18 lagA_18 lagK_18 0 =
    some (718348407, [Int.ofNat 315391342531165009425113, Int.ofNat 159713112179373666836, Int.ofNat 11370989049114350, Int.negSucc 8349211502404, Int.ofNat 2633954024, Int.negSucc 735147, Int.ofNat 202]) := by
  decide +kernel

@[expose] def lagA_19 : List (List Int) := (GranvilleLumley.VolterraData0S1.b9.drop 193) ++ (GranvilleLumley.VolterraData0S1.b10.take 193)
@[expose] def lagK_19 : List (List Int) := List.replicate 200 (initRow 6 scale80)
theorem lagA_19_len : lagA_19.length = 200 := by unfold lagA_19; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b9_len, GranvilleLumley.VolterraData0S1.b10_len]; decide
theorem lagK_19_len : lagK_19.length = 200 := by unfold lagK_19; simp only [List.length_replicate]
theorem seg_19 :
    checkActiveLoop weights6 5607 [Int.ofNat 315391342531165009425113, Int.ofNat 159713112179373666836, Int.ofNat 11370989049114350, Int.negSucc 8349211502404, Int.ofNat 2633954024, Int.negSucc 735147, Int.ofNat 202]
      GranvilleLumley.VolterraData0S2.b19 lagA_19 lagK_19 0 =
    some (754601201, [Int.ofNat 347726002177622823627631, Int.ofNat 163338372351564546185, Int.ofNat 6939300491327163, Int.negSucc 6506649008315, Int.ofNat 2005939540, Int.negSucc 533647, Int.ofNat 138]) := by
  decide +kernel

@[expose] def lagA_20 : List (List Int) := (GranvilleLumley.VolterraData0S1.b10.drop 193) ++ (GranvilleLumley.VolterraData0S1.b11.take 193)
@[expose] def lagK_20 : List (List Int) := List.replicate 200 (initRow 6 scale80)
theorem lagA_20_len : lagA_20.length = 200 := by unfold lagA_20; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b10_len, GranvilleLumley.VolterraData0S1.b11_len]; decide
theorem lagK_20_len : lagK_20.length = 200 := by unfold lagK_20; simp only [List.length_replicate]
theorem seg_20 :
    checkActiveLoop weights6 5807 [Int.ofNat 347726002177622823627631, Int.ofNat 163338372351564546185, Int.ofNat 6939300491327163, Int.negSucc 6506649008315, Int.ofNat 2005939540, Int.negSucc 533647, Int.ofNat 138]
      GranvilleLumley.VolterraData0S2.b20 lagA_20 lagK_20 0 =
    some (750740507, [Int.ofNat 380622242619749857319564, Int.ofNat 165393465706146674209, Int.ofNat 3477135631029358, Int.negSucc 5095104412051, Int.ofNat 1546085400, Int.negSucc 394321, Int.ofNat 97]) := by
  decide +kernel

@[expose] def lagA_21 : List (List Int) := (GranvilleLumley.VolterraData0S1.b11.drop 193) ++ (GranvilleLumley.VolterraData0S1.b12.take 193)
@[expose] def lagK_21 : List (List Int) := List.replicate 200 (initRow 6 scale80)
theorem lagA_21_len : lagA_21.length = 200 := by unfold lagA_21; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b11_len, GranvilleLumley.VolterraData0S1.b12_len]; decide
theorem lagK_21_len : lagK_21.length = 200 := by unfold lagK_21; simp only [List.length_replicate]
theorem seg_21 :
    checkActiveLoop weights6 6007 [Int.ofNat 380622242619749857319564, Int.ofNat 165393465706146674209, Int.ofNat 3477135631029358, Int.negSucc 5095104412051, Int.ofNat 1546085400, Int.negSucc 394321, Int.ofNat 97]
      GranvilleLumley.VolterraData0S2.b21 lagA_21 lagK_21 0 =
    some (768968170, [Int.ofNat 413801613810108574650926, Int.ofNat 166219403367244251531, Int.ofNat 761761060950195, Int.negSucc 4001710851661, Int.ofNat 1203785090, Int.negSucc 295786, Int.ofNat 69]) := by
  decide +kernel

@[expose] def lagA_22 : List (List Int) := (GranvilleLumley.VolterraData0S1.b12.drop 193) ++ (GranvilleLumley.VolterraData0S1.b13.take 193)
@[expose] def lagK_22 : List (List Int) := List.replicate 91 (initRow 6 scale80) ++ (GranvilleLumley.VolterraData0S0.b0.take 109)
theorem lagA_22_len : lagA_22.length = 200 := by unfold lagA_22; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b12_len, GranvilleLumley.VolterraData0S1.b13_len]; decide
theorem lagK_22_len : lagK_22.length = 200 := by unfold lagK_22; simp only [List.length_append, List.length_replicate, List.length_take, GranvilleLumley.VolterraData0S0.b0_len]; decide
theorem seg_22 :
    checkActiveLoop weights6 6207 [Int.ofNat 413801613810108574650926, Int.ofNat 166219403367244251531, Int.ofNat 761761060950195, Int.negSucc 4001710851661, Int.ofNat 1203785090, Int.negSucc 295786, Int.ofNat 69]
      GranvilleLumley.VolterraData0S2.b22 lagA_22 lagK_22 0 =
    some (858230361, [Int.ofNat 446200584753962562877511, Int.ofNat 150640599250509694453, Int.negSucc 69958191544234715, Int.ofNat 14054744114906, Int.negSucc 3469561180, Int.ofNat 1049313, Int.negSucc 362]) := by
  decide +kernel

@[expose] def lagA_23 : List (List Int) := (GranvilleLumley.VolterraData0S1.b13.drop 193) ++ (GranvilleLumley.VolterraData0S1.b14.take 193)
@[expose] def lagK_23 : List (List Int) := (GranvilleLumley.VolterraData0S0.b0.drop 109) ++ (GranvilleLumley.VolterraData0S0.b1.take 109)
theorem lagA_23_len : lagA_23.length = 200 := by unfold lagA_23; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b13_len, GranvilleLumley.VolterraData0S1.b14_len]; decide
theorem lagK_23_len : lagK_23.length = 200 := by unfold lagK_23; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b0_len, GranvilleLumley.VolterraData0S0.b1_len]; decide
theorem seg_23 :
    checkActiveLoop weights6 6407 [Int.ofNat 446200584753962562877511, Int.ofNat 150640599250509694453, Int.negSucc 69958191544234715, Int.ofNat 14054744114906, Int.negSucc 3469561180, Int.ofNat 1049313, Int.negSucc 362]
      GranvilleLumley.VolterraData0S2.b23 lagA_23 lagK_23 0 =
    some (857870413, [Int.ofNat 473637577773850715325623, Int.ofNat 124240619832597886099, Int.negSucc 62281974718006272, Int.ofNat 11647532071882, Int.negSucc 2605093202, Int.ofNat 707879, Int.negSucc 219]) := by
  decide +kernel

@[expose] def lagA_24 : List (List Int) := (GranvilleLumley.VolterraData0S1.b14.drop 193) ++ (GranvilleLumley.VolterraData0S1.b15.take 193)
@[expose] def lagK_24 : List (List Int) := (GranvilleLumley.VolterraData0S0.b1.drop 109) ++ (GranvilleLumley.VolterraData0S0.b2.take 109)
theorem lagA_24_len : lagA_24.length = 200 := by unfold lagA_24; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b14_len, GranvilleLumley.VolterraData0S1.b15_len]; decide
theorem lagK_24_len : lagK_24.length = 200 := by unfold lagK_24; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b1_len, GranvilleLumley.VolterraData0S0.b2_len]; decide
theorem seg_24 :
    checkActiveLoop weights6 6607 [Int.ofNat 473637577773850715325623, Int.ofNat 124240619832597886099, Int.negSucc 62281974718006272, Int.ofNat 11647532071882, Int.negSucc 2605093202, Int.ofNat 707879, Int.negSucc 219]
      GranvilleLumley.VolterraData0S2.b24 lagA_24 lagK_24 0 =
    some (891486339, [Int.ofNat 496083648162545845518496, Int.ofNat 100647441470620007584, Int.negSucc 55866880720916984, Int.ofNat 9815084586861, Int.negSucc 2011227296, Int.ofNat 495801, Int.negSucc 139]) := by
  decide +kernel

@[expose] def lagA_25 : List (List Int) := (GranvilleLumley.VolterraData0S1.b15.drop 193) ++ (GranvilleLumley.VolterraData0S1.b16.take 193)
@[expose] def lagK_25 : List (List Int) := (GranvilleLumley.VolterraData0S0.b2.drop 109) ++ (GranvilleLumley.VolterraData0S0.b3.take 109)
theorem lagA_25_len : lagA_25.length = 200 := by unfold lagA_25; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b15_len, GranvilleLumley.VolterraData0S1.b16_len]; decide
theorem lagK_25_len : lagK_25.length = 200 := by unfold lagK_25; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b2_len, GranvilleLumley.VolterraData0S0.b3_len]; decide
theorem seg_25 :
    checkActiveLoop weights6 6807 [Int.ofNat 496083648162545845518496, Int.ofNat 100647441470620007584, Int.negSucc 55866880720916984, Int.ofNat 9815084586861, Int.negSucc 2011227296, Int.ofNat 495801, Int.negSucc 139]
      GranvilleLumley.VolterraData0S2.b25 lagA_25 lagK_25 0 =
    some (901605372, [Int.ofNat 514053914140708207514292, Int.ofNat 79417855215685832235, Int.negSucc 50423959083351562, Int.ofNat 8384175867164, Int.negSucc 1588870959, Int.ofNat 358370, Int.negSucc 92]) := by
  decide +kernel

@[expose] def lagA_26 : List (List Int) := (GranvilleLumley.VolterraData0S1.b16.drop 193) ++ (GranvilleLumley.VolterraData0S1.b17.take 193)
@[expose] def lagK_26 : List (List Int) := (GranvilleLumley.VolterraData0S0.b3.drop 109) ++ (GranvilleLumley.VolterraData0S0.b4.take 109)
theorem lagA_26_len : lagA_26.length = 200 := by unfold lagA_26; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b16_len, GranvilleLumley.VolterraData0S1.b17_len]; decide
theorem lagK_26_len : lagK_26.length = 200 := by unfold lagK_26; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b3_len, GranvilleLumley.VolterraData0S0.b4_len]; decide
theorem seg_26 :
    checkActiveLoop weights6 7007 [Int.ofNat 514053914140708207514292, Int.ofNat 79417855215685832235, Int.negSucc 50423959083351562, Int.ofNat 8384175867164, Int.negSucc 1588870959, Int.ofNat 358370, Int.negSucc 92]
      GranvilleLumley.VolterraData0S2.b26 lagA_26 lagK_26 0 =
    some (909759858, [Int.ofNat 527985167094350636622783, Int.ofNat 60206228733165070716, Int.negSucc 45748175258220851, Int.ofNat 7242930861737, Int.negSucc 1279582219, Int.ofNat 266057, Int.negSucc 62]) := by
  decide +kernel

end GranvilleLumley.VolterraCert0S2
