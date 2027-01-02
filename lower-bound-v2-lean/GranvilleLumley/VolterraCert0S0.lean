module

public import GranvilleLumley.VolterraCore
public import GranvilleLumley.VolterraData0S0

public section

namespace GranvilleLumley.VolterraCert0S0

open GranvilleLumley.VolterraCore

@[expose] def lagA_0 : List (List Int) := List.replicate 200 (initRow 6 scale80)
@[expose] def lagK_0 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_0_len : lagA_0.length = 200 := by unfold lagA_0; simp only [List.length_replicate]
theorem lagK_0_len : lagK_0.length = 200 := by unfold lagK_0; simp only [List.length_replicate]
theorem seg_0 :
    checkActiveLoop weights6 1807 (initRow 6 scale80)
      GranvilleLumley.VolterraData0S0.b0 lagA_0 lagK_0 0 =
    some (543298121, [Int.ofNat 1082623683969549801601704, Int.negSucc 602654944972397395167, Int.ofNat 150213096952242621, Int.negSucc 49921268511878, Int.ofNat 18664482245, Int.negSucc 7443462, Int.ofNat 3092]) := by
  decide +kernel

@[expose] def lagA_1 : List (List Int) := List.replicate 200 (initRow 6 scale80)
@[expose] def lagK_1 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_1_len : lagA_1.length = 200 := by unfold lagA_1; simp only [List.length_replicate]
theorem lagK_1_len : lagK_1.length = 200 := by unfold lagK_1; simp only [List.length_replicate]
theorem seg_1 :
    checkActiveLoop weights6 2007 [Int.ofNat 1082623683969549801601704, Int.negSucc 602654944972397395167, Int.ofNat 150213096952242621, Int.negSucc 49921268511878, Int.ofNat 18664482245, Int.negSucc 7443462, Int.ofNat 3092]
      GranvilleLumley.VolterraData0S0.b1 lagA_1 lagK_1 0 =
    some (438161131, [Int.ofNat 967729512310667541578537, Int.negSucc 548017143977619752812, Int.ofNat 124210594736541195, Int.negSucc 37537199980821, Int.ofNat 12761967355, Int.negSucc 4628092, Int.ofNat 1748]) := by
  decide +kernel

@[expose] def lagA_2 : List (List Int) := List.replicate 200 (initRow 6 scale80)
@[expose] def lagK_2 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_2_len : lagA_2.length = 200 := by unfold lagA_2; simp only [List.length_replicate]
theorem lagK_2_len : lagK_2.length = 200 := by unfold lagK_2; simp only [List.length_replicate]
theorem seg_2 :
    checkActiveLoop weights6 2207 [Int.ofNat 967729512310667541578537, Int.negSucc 548017143977619752812, Int.ofNat 124210594736541195, Int.negSucc 37537199980821, Int.ofNat 12761967355, Int.negSucc 4628092, Int.ofNat 1748]
      GranvilleLumley.VolterraData0S0.b2 lagA_2 lagK_2 0 =
    some (390909673, [Int.ofNat 862813251697012332955230, Int.negSucc 502462934170668817416, Int.ofNat 104418731124411641, Int.negSucc 28932870912831, Int.ofNat 9018974723, Int.negSucc 2998827, Int.ofNat 1039]) := by
  decide +kernel

@[expose] def lagA_3 : List (List Int) := List.replicate 200 (initRow 6 scale80)
@[expose] def lagK_3 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_3_len : lagA_3.length = 200 := by unfold lagA_3; simp only [List.length_replicate]
theorem lagK_3_len : lagK_3.length = 200 := by unfold lagK_3; simp only [List.length_replicate]
theorem seg_3 :
    checkActiveLoop weights6 2407 [Int.ofNat 862813251697012332955230, Int.negSucc 502462934170668817416, Int.ofNat 104418731124411641, Int.negSucc 28932870912831, Int.ofNat 9018974723, Int.negSucc 2998827, Int.ofNat 1039]
      GranvilleLumley.VolterraData0S0.b3 lagA_3 lagK_3 0 =
    some (370696837, [Int.ofNat 766279483934113659716796, Int.negSucc 463900928478368831429, Int.ofNat 89006317820101464, Int.negSucc 22769587572294, Int.ofNat 6553027889, Int.negSucc 2011673, Int.ofNat 643]) := by
  decide +kernel

@[expose] def lagA_4 : List (List Int) := List.replicate 200 (initRow 6 scale80)
@[expose] def lagK_4 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_4_len : lagA_4.length = 200 := by unfold lagA_4; simp only [List.length_replicate]
theorem lagK_4_len : lagK_4.length = 200 := by unfold lagK_4; simp only [List.length_replicate]
theorem seg_4 :
    checkActiveLoop weights6 2607 [Int.ofNat 766279483934113659716796, Int.negSucc 463900928478368831429, Int.ofNat 89006317820101464, Int.negSucc 22769587572294, Int.ofNat 6553027889, Int.negSucc 2011673, Int.ofNat 643]
      GranvilleLumley.VolterraData0S0.b4 lagA_4 lagK_4 0 =
    some (379870466, [Int.ofNat 676887273991722679522680, Int.negSucc 430836001288178608234, Int.ofNat 76770492032818711, Int.negSucc 18239603714140, Int.ofNat 4875161363, Int.negSucc 1389924, Int.ofNat 413]) := by
  decide +kernel

@[expose] def lagA_5 : List (List Int) := List.replicate 200 (initRow 6 scale80)
@[expose] def lagK_5 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_5_len : lagA_5.length = 200 := by unfold lagA_5; simp only [List.length_replicate]
theorem lagK_5_len : lagK_5.length = 200 := by unfold lagK_5; simp only [List.length_replicate]
theorem seg_5 :
    checkActiveLoop weights6 2807 [Int.ofNat 676887273991722679522680, Int.negSucc 430836001288178608234, Int.ofNat 76770492032818711, Int.negSucc 18239603714140, Int.ofNat 4875161363, Int.negSucc 1389924, Int.ofNat 413]
      GranvilleLumley.VolterraData0S0.b5 lagA_5 lagK_5 0 =
    some (380273823, [Int.ofNat 593652356966754572724681, Int.negSucc 402170931342192007553, Int.ofNat 66894699158714572, Int.negSucc 14835817067800, Int.ofNat 3701551165, Int.negSucc 985109, Int.ofNat 273]) := by
  decide +kernel

@[expose] def lagA_6 : List (List Int) := List.replicate 200 (initRow 6 scale80)
@[expose] def lagK_6 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_6_len : lagA_6.length = 200 := by unfold lagA_6; simp only [List.length_replicate]
theorem lagK_6_len : lagK_6.length = 200 := by unfold lagK_6; simp only [List.length_replicate]
theorem seg_6 :
    checkActiveLoop weights6 3007 [Int.ofNat 593652356966754572724681, Int.negSucc 402170931342192007553, Int.ofNat 66894699158714572, Int.negSucc 14835817067800, Int.ofNat 3701551165, Int.negSucc 985109, Int.ofNat 273]
      GranvilleLumley.VolterraData0S0.b6 lagA_6 lagK_6 0 =
    some (411019568, [Int.ofNat 515780895910903096300355, Int.negSucc 377082289337064620930, Int.ofNat 58808841131794233, Int.negSucc 12228912691160, Int.ofNat 2860787436, Int.negSucc 713857, Int.ofNat 186]) := by
  decide +kernel

@[expose] def lagA_7 : List (List Int) := List.replicate 200 (initRow 6 scale80)
@[expose] def lagK_7 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_7_len : lagA_7.length = 200 := by unfold lagA_7; simp only [List.length_replicate]
theorem lagK_7_len : lagK_7.length = 200 := by unfold lagK_7; simp only [List.length_replicate]
theorem seg_7 :
    checkActiveLoop weights6 3207 [Int.ofNat 515780895910903096300355, Int.negSucc 377082289337064620930, Int.ofNat 58808841131794233, Int.negSucc 12228912691160, Int.ofNat 2860787436, Int.negSucc 713857, Int.ofNat 186]
      GranvilleLumley.VolterraData0S0.b7 lagA_7 lagK_7 0 =
    some (424483880, [Int.ofNat 442623320485674001569498, Int.negSucc 354940052734770750060, Int.ofNat 52105116373278149, Int.negSucc 10198691793555, Int.ofNat 2245748340, Int.negSucc 527480, Int.ofNat 129]) := by
  decide +kernel

@[expose] def lagA_8 : List (List Int) := List.replicate 200 (initRow 6 scale80)
@[expose] def lagK_8 : List (List Int) := List.replicate 200 (zeroRow 7)
theorem lagA_8_len : lagA_8.length = 200 := by unfold lagA_8; simp only [List.length_replicate]
theorem lagK_8_len : lagK_8.length = 200 := by unfold lagK_8; simp only [List.length_replicate]
theorem seg_8 :
    checkActiveLoop weights6 3407 [Int.ofNat 442623320485674001569498, Int.negSucc 354940052734770750060, Int.ofNat 52105116373278149, Int.negSucc 10198691793555, Int.ofNat 2245748340, Int.negSucc 527480, Int.ofNat 129]
      GranvilleLumley.VolterraData0S0.b8 lagA_8 lagK_8 0 =
    some (443466764, [Int.ofNat 373641357327088684325926, Int.negSucc 335253971052309809956, Int.ofNat 46485575575750112, Int.negSucc 8594116394111, Int.ofNat 1787461812, Int.negSucc 396552, Int.ofNat 92]) := by
  decide +kernel

end GranvilleLumley.VolterraCert0S0
