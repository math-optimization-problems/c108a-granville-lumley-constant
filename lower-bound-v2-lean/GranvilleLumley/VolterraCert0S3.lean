module

public import GranvilleLumley.VolterraCore
public import GranvilleLumley.VolterraData0S0
public import GranvilleLumley.VolterraData0S1
public import GranvilleLumley.VolterraData0S2
public import GranvilleLumley.VolterraData0S3

public section

namespace GranvilleLumley.VolterraCert0S3

open GranvilleLumley.VolterraCore

@[expose] def lagA_27 : List (List Int) := (GranvilleLumley.VolterraData0S1.b17.drop 193) ++ (GranvilleLumley.VolterraData0S2.b18.take 193)
@[expose] def lagK_27 : List (List Int) := (GranvilleLumley.VolterraData0S0.b4.drop 109) ++ (GranvilleLumley.VolterraData0S0.b5.take 109)
theorem lagA_27_len : lagA_27.length = 200 := by unfold lagA_27; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b17_len, GranvilleLumley.VolterraData0S2.b18_len]; decide
theorem lagK_27_len : lagK_27.length = 200 := by unfold lagK_27; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b4_len, GranvilleLumley.VolterraData0S0.b5_len]; decide
theorem seg_27 :
    checkActiveLoop weights6 7207 [Int.ofNat 527985167094350636622783, Int.ofNat 60206228733165070716, Int.negSucc 45748175258220851, Int.ofNat 7242930861737, Int.negSucc 1279582219, Int.ofNat 266057, Int.negSucc 62]
      GranvilleLumley.VolterraData0S3.b27 lagA_27 lagK_27 0 =
    some (961669341, [Int.ofNat 538252646123728796927072, Int.ofNat 42741209277611216738, Int.negSucc 41656746913744361, Int.ofNat 6431852637936, Int.negSucc 916193080, Int.ofNat 140178, Int.negSucc 24]) := by
  decide +kernel

@[expose] def lagA_28 : List (List Int) := (GranvilleLumley.VolterraData0S2.b18.drop 193) ++ (GranvilleLumley.VolterraData0S2.b19.take 193)
@[expose] def lagK_28 : List (List Int) := (GranvilleLumley.VolterraData0S0.b5.drop 109) ++ (GranvilleLumley.VolterraData0S0.b6.take 109)
theorem lagA_28_len : lagA_28.length = 200 := by unfold lagA_28; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S2.b18_len, GranvilleLumley.VolterraData0S2.b19_len]; decide
theorem lagK_28_len : lagK_28.length = 200 := by unfold lagK_28; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b5_len, GranvilleLumley.VolterraData0S0.b6_len]; decide
theorem seg_28 :
    checkActiveLoop weights6 7407 [Int.ofNat 538252646123728796927072, Int.ofNat 42741209277611216738, Int.negSucc 41656746913744361, Int.ofNat 6431852637936, Int.negSucc 916193080, Int.ofNat 140178, Int.negSucc 24]
      GranvilleLumley.VolterraData0S3.b28 lagA_28 lagK_28 0 =
    some (937933067, [Int.ofNat 545184650343266623295629, Int.ofNat 26822090522686468106, Int.negSucc 38006871540408375, Int.ofNat 5751260573975, Int.negSucc 789606179, Int.ofNat 114218, Int.negSucc 18]) := by
  decide +kernel

@[expose] def lagA_29 : List (List Int) := (GranvilleLumley.VolterraData0S2.b19.drop 193) ++ (GranvilleLumley.VolterraData0S2.b20.take 193)
@[expose] def lagK_29 : List (List Int) := (GranvilleLumley.VolterraData0S0.b6.drop 109) ++ (GranvilleLumley.VolterraData0S0.b7.take 109)
theorem lagA_29_len : lagA_29.length = 200 := by unfold lagA_29; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S2.b19_len, GranvilleLumley.VolterraData0S2.b20_len]; decide
theorem lagK_29_len : lagK_29.length = 200 := by unfold lagK_29; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b6_len, GranvilleLumley.VolterraData0S0.b7_len]; decide
theorem seg_29 :
    checkActiveLoop weights6 7607 [Int.ofNat 545184650343266623295629, Int.ofNat 26822090522686468106, Int.negSucc 38006871540408375, Int.ofNat 5751260573975, Int.negSucc 789606179, Int.ofNat 114218, Int.negSucc 18]
      GranvilleLumley.VolterraData0S3.b29 lagA_29 lagK_29 0 =
    some (977689569, [Int.ofNat 549073575694733372000301, Int.ofNat 12285105056311193318, Int.negSucc 34736910384325272, Int.ofNat 5162451345499, Int.negSucc 685710230, Int.ofNat 94429, Int.negSucc 13]) := by
  decide +kernel

@[expose] def lagA_30 : List (List Int) := (GranvilleLumley.VolterraData0S2.b20.drop 193) ++ (GranvilleLumley.VolterraData0S2.b21.take 193)
@[expose] def lagK_30 : List (List Int) := (GranvilleLumley.VolterraData0S0.b7.drop 109) ++ (GranvilleLumley.VolterraData0S0.b8.take 109)
theorem lagA_30_len : lagA_30.length = 200 := by unfold lagA_30; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S2.b20_len, GranvilleLumley.VolterraData0S2.b21_len]; decide
theorem lagK_30_len : lagK_30.length = 200 := by unfold lagK_30; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b7_len, GranvilleLumley.VolterraData0S0.b8_len]; decide
theorem seg_30 :
    checkActiveLoop weights6 7807 [Int.ofNat 549073575694733372000301, Int.ofNat 12285105056311193318, Int.negSucc 34736910384325272, Int.ofNat 5162451345499, Int.negSucc 685710230, Int.ofNat 94429, Int.negSucc 13]
      GranvilleLumley.VolterraData0S3.b30 lagA_30 lagK_30 0 =
    some (1007925995, [Int.ofNat 550181352087895484875151, Int.negSucc 1011378911354262519, Int.negSucc 31796786581355085, Int.ofNat 4649474891174, Int.negSucc 599297052, Int.ofNat 79013, Int.negSucc 10]) := by
  decide +kernel

@[expose] def lagA_31 : List (List Int) := (GranvilleLumley.VolterraData0S2.b21.drop 193) ++ (GranvilleLumley.VolterraData0S2.b22.take 193)
@[expose] def lagK_31 : List (List Int) := (GranvilleLumley.VolterraData0S0.b8.drop 109) ++ (GranvilleLumley.VolterraData0S1.b9.take 109)
theorem lagA_31_len : lagA_31.length = 200 := by unfold lagA_31; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S2.b21_len, GranvilleLumley.VolterraData0S2.b22_len]; decide
theorem lagK_31_len : lagK_31.length = 200 := by unfold lagK_31; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S0.b8_len, GranvilleLumley.VolterraData0S1.b9_len]; decide
theorem seg_31 :
    checkActiveLoop weights6 8007 [Int.ofNat 550181352087895484875151, Int.negSucc 1011378911354262519, Int.negSucc 31796786581355085, Int.ofNat 4649474891174, Int.negSucc 599297052, Int.ofNat 79013, Int.negSucc 10]
      GranvilleLumley.VolterraData0S3.b31 lagA_31 lagK_31 0 =
    some (1041475020, [Int.ofNat 548750313525932546829304, Int.negSucc 12989565389220839492, Int.negSucc 27196643066001718, Int.ofNat 10209622156818, Int.negSucc 2510809413, Int.ofNat 610566, Int.negSucc 158]) := by
  decide +kernel

@[expose] def lagA_32 : List (List Int) := (GranvilleLumley.VolterraData0S2.b22.drop 193) ++ (GranvilleLumley.VolterraData0S2.b23.take 193)
@[expose] def lagK_32 : List (List Int) := (GranvilleLumley.VolterraData0S1.b9.drop 109) ++ (GranvilleLumley.VolterraData0S1.b10.take 109)
theorem lagA_32_len : lagA_32.length = 200 := by unfold lagA_32; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S2.b22_len, GranvilleLumley.VolterraData0S2.b23_len]; decide
theorem lagK_32_len : lagK_32.length = 200 := by unfold lagK_32; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b9_len, GranvilleLumley.VolterraData0S1.b10_len]; decide
theorem seg_32 :
    checkActiveLoop weights6 8207 [Int.ofNat 548750313525932546829304, Int.negSucc 12989565389220839492, Int.negSucc 27196643066001718, Int.ofNat 10209622156818, Int.negSucc 2510809413, Int.ofNat 610566, Int.negSucc 158]
      GranvilleLumley.VolterraData0S3.b32 lagA_32 lagK_32 0 =
    some (1101878187, [Int.ofNat 545142380163697942489060, Int.negSucc 22718815526223434290, Int.negSucc 21628152204504742, Int.ofNat 8422075183997, Int.negSucc 1984355221, Int.ofNat 452317, Int.negSucc 108]) := by
  decide +kernel

@[expose] def lagA_33 : List (List Int) := (GranvilleLumley.VolterraData0S2.b23.drop 193) ++ (GranvilleLumley.VolterraData0S2.b24.take 193)
@[expose] def lagK_33 : List (List Int) := (GranvilleLumley.VolterraData0S1.b10.drop 109) ++ (GranvilleLumley.VolterraData0S1.b11.take 109)
theorem lagA_33_len : lagA_33.length = 200 := by unfold lagA_33; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S2.b23_len, GranvilleLumley.VolterraData0S2.b24_len]; decide
theorem lagK_33_len : lagK_33.length = 200 := by unfold lagK_33; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b10_len, GranvilleLumley.VolterraData0S1.b11_len]; decide
theorem seg_33 :
    checkActiveLoop weights6 8407 [Int.ofNat 545142380163697942489060, Int.negSucc 22718815526223434290, Int.negSucc 21628152204504742, Int.ofNat 8422075183997, Int.negSucc 1984355221, Int.ofNat 452317, Int.negSucc 108]
      GranvilleLumley.VolterraData0S3.b33 lagA_33 lagK_33 0 =
    some (1077453998, [Int.ofNat 539797830725122575573331, Int.negSucc 30419505190236808817, Int.negSucc 17017401256878186, Int.ofNat 6999562797160, Int.negSucc 1590207341, Int.ofNat 342355, Int.negSucc 76]) := by
  decide +kernel

@[expose] def lagA_34 : List (List Int) := (GranvilleLumley.VolterraData0S2.b24.drop 193) ++ (GranvilleLumley.VolterraData0S2.b25.take 193)
@[expose] def lagK_34 : List (List Int) := (GranvilleLumley.VolterraData0S1.b11.drop 109) ++ (GranvilleLumley.VolterraData0S1.b12.take 109)
theorem lagA_34_len : lagA_34.length = 200 := by unfold lagA_34; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S2.b24_len, GranvilleLumley.VolterraData0S2.b25_len]; decide
theorem lagK_34_len : lagK_34.length = 200 := by unfold lagK_34; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b11_len, GranvilleLumley.VolterraData0S1.b12_len]; decide
theorem seg_34 :
    checkActiveLoop weights6 8607 [Int.ofNat 539797830725122575573331, Int.negSucc 30419505190236808817, Int.negSucc 17017401256878186, Int.ofNat 6999562797160, Int.negSucc 1590207341, Int.ofNat 342355, Int.negSucc 76]
      GranvilleLumley.VolterraData0S3.b34 lagA_34 lagK_34 0 =
    some (1115859354, [Int.ofNat 533086790671642367117197, Int.negSucc 36434805569883727405, Int.negSucc 13173651793530551, Int.ofNat 5853006914369, Int.negSucc 1289248765, Int.ofNat 263790, Int.negSucc 55]) := by
  decide +kernel

@[expose] def lagA_35 : List (List Int) := (GranvilleLumley.VolterraData0S2.b25.drop 193) ++ (GranvilleLumley.VolterraData0S2.b26.take 169)
@[expose] def lagK_35 : List (List Int) := (GranvilleLumley.VolterraData0S1.b12.drop 109) ++ (GranvilleLumley.VolterraData0S1.b13.take 85)
theorem lagA_35_len : lagA_35.length = 176 := by unfold lagA_35; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S2.b25_len, GranvilleLumley.VolterraData0S2.b26_len]; decide
theorem lagK_35_len : lagK_35.length = 176 := by unfold lagK_35; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData0S1.b12_len, GranvilleLumley.VolterraData0S1.b13_len]; decide
theorem seg_35 :
    checkActiveLoop weights6 8807 [Int.ofNat 533086790671642367117197, Int.negSucc 36434805569883727405, Int.negSucc 13173651793530551, Int.ofNat 5853006914369, Int.negSucc 1289248765, Int.ofNat 263790, Int.negSucc 55]
      GranvilleLumley.VolterraData0S3.b35 lagA_35 lagK_35 0 =
    some (995835034, [Int.ofNat 526296913043848586696850, Int.negSucc 40554925841878079162, Int.ofNat 4675634190241277, Int.ofNat 2796986859179, Int.negSucc 771179709, Int.ofNat 168246, Int.negSucc 35]) := by
  decide +kernel

end GranvilleLumley.VolterraCert0S3
