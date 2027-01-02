module

public import GranvilleLumley.VolterraCore
public import GranvilleLumley.VolterraData1S1
public import GranvilleLumley.VolterraData1S2

public section

namespace GranvilleLumley.VolterraCert1S2

open GranvilleLumley.VolterraCore

@[expose] def lagA_18 : List (List Int) := (GranvilleLumley.VolterraData1S1.b16.drop 13) ++ (GranvilleLumley.VolterraData1S1.b17.take 13)
@[expose] def lagK_18 : List (List Int) := (GranvilleLumley.VolterraData1S1.b12.drop 54) ++ (GranvilleLumley.VolterraData1S1.b13.take 54)
theorem lagA_18_len : lagA_18.length = 100 := by unfold lagA_18; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b16_len, GranvilleLumley.VolterraData1S1.b17_len]; decide
theorem lagK_18_len : lagK_18.length = 100 := by unfold lagK_18; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b12_len, GranvilleLumley.VolterraData1S1.b13_len]; decide
theorem seg_18 :
    checkActiveLoop weights14 1987 [Int.ofNat 414302701509579153793198, Int.negSucc 5131879994089786066, Int.ofNat 16620595071359957, Int.ofNat 12214408571829, Int.negSucc 141391505788, Int.ofNat 198371595, Int.negSucc 196174, Int.ofNat 176, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S2.b18 lagA_18 lagK_18 0 =
    some (147528434339, [Int.ofNat 413955868861375701804771, Int.negSucc 1900755321476142309, Int.ofNat 13973879481493543, Int.negSucc 22356628951364, Int.negSucc 35765672851, Int.ofNat 146636312, Int.negSucc 254550, Int.ofNat 365, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_19 : List (List Int) := (GranvilleLumley.VolterraData1S1.b17.drop 13) ++ (GranvilleLumley.VolterraData1S2.b18.take 13)
@[expose] def lagK_19 : List (List Int) := (GranvilleLumley.VolterraData1S1.b13.drop 54) ++ (GranvilleLumley.VolterraData1S1.b14.take 54)
theorem lagA_19_len : lagA_19.length = 100 := by unfold lagA_19; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b17_len, GranvilleLumley.VolterraData1S2.b18_len]; decide
theorem lagK_19_len : lagK_19.length = 100 := by unfold lagK_19; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b13_len, GranvilleLumley.VolterraData1S1.b14_len]; decide
theorem seg_19 :
    checkActiveLoop weights14 2087 [Int.ofNat 413955868861375701804771, Int.negSucc 1900755321476142309, Int.ofNat 13973879481493543, Int.negSucc 22356628951364, Int.negSucc 35765672851, Int.ofNat 146636312, Int.negSucc 254550, Int.ofNat 365, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S2.b19 lagA_19 lagK_19 0 =
    some (156860980848, [Int.ofNat 413880842757515881642263, Int.ofNat 140506747710555642, Int.ofNat 6270585230332818, Int.negSucc 25861244769404, Int.ofNat 32573045276, Int.ofNat 14845130, Int.negSucc 61104, Int.ofNat 94, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_20 : List (List Int) := (GranvilleLumley.VolterraData1S2.b18.drop 13) ++ (GranvilleLumley.VolterraData1S2.b19.take 13)
@[expose] def lagK_20 : List (List Int) := (GranvilleLumley.VolterraData1S1.b14.drop 54) ++ (GranvilleLumley.VolterraData1S1.b15.take 54)
theorem lagA_20_len : lagA_20.length = 100 := by unfold lagA_20; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S2.b18_len, GranvilleLumley.VolterraData1S2.b19_len]; decide
theorem lagK_20_len : lagK_20.length = 100 := by unfold lagK_20; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b14_len, GranvilleLumley.VolterraData1S1.b15_len]; decide
theorem seg_20 :
    checkActiveLoop weights14 2187 [Int.ofNat 413880842757515881642263, Int.ofNat 140506747710555642, Int.ofNat 6270585230332818, Int.negSucc 25861244769404, Int.ofNat 32573045276, Int.ofNat 14845130, Int.negSucc 61104, Int.ofNat 94, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S2.b20 lagA_20 lagK_20 0 =
    some (156757379493, [Int.ofNat 413935076319626421239435, Int.ofNat 752435596381628346, Int.ofNat 513841258187231, Int.negSucc 12667784905359, Int.ofNat 30684817919, Int.negSucc 16387484, Int.negSucc 20824, Int.ofNat 64, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_21 : List (List Int) := (GranvilleLumley.VolterraData1S2.b19.drop 13) ++ (GranvilleLumley.VolterraData1S2.b20.take 13)
@[expose] def lagK_21 : List (List Int) := (GranvilleLumley.VolterraData1S1.b15.drop 54) ++ (GranvilleLumley.VolterraData1S1.b16.take 54)
theorem lagA_21_len : lagA_21.length = 100 := by unfold lagA_21; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S2.b19_len, GranvilleLumley.VolterraData1S2.b20_len]; decide
theorem lagK_21_len : lagK_21.length = 100 := by unfold lagK_21; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b15_len, GranvilleLumley.VolterraData1S1.b16_len]; decide
theorem seg_21 :
    checkActiveLoop weights14 2287 [Int.ofNat 413935076319626421239435, Int.ofNat 752435596381628346, Int.ofNat 513841258187231, Int.negSucc 12667784905359, Int.ofNat 30684817919, Int.negSucc 16387484, Int.negSucc 20824, Int.ofNat 64, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S2.b21 lagA_21 lagK_21 0 =
    some (150268806688, [Int.ofNat 414005679738977628209950, Int.ofNat 588834629031136777, Int.negSucc 1630420073257067, Int.negSucc 2327856139137, Int.ofNat 19287341238, Int.negSucc 40800765, Int.ofNat 48459, Int.negSucc 47, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_22 : List (List Int) := (GranvilleLumley.VolterraData1S2.b20.drop 13) ++ (GranvilleLumley.VolterraData1S2.b21.take 13)
@[expose] def lagK_22 : List (List Int) := (GranvilleLumley.VolterraData1S1.b16.drop 54) ++ (GranvilleLumley.VolterraData1S1.b17.take 54)
theorem lagA_22_len : lagA_22.length = 100 := by unfold lagA_22; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S2.b20_len, GranvilleLumley.VolterraData1S2.b21_len]; decide
theorem lagK_22_len : lagK_22.length = 100 := by unfold lagK_22; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b16_len, GranvilleLumley.VolterraData1S1.b17_len]; decide
theorem seg_22 :
    checkActiveLoop weights14 2387 [Int.ofNat 414005679738977628209950, Int.ofNat 588834629031136777, Int.negSucc 1630420073257067, Int.negSucc 2327856139137, Int.ofNat 19287341238, Int.negSucc 40800765, Int.ofNat 48459, Int.negSucc 47, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S2.b22 lagA_22 lagK_22 0 =
    some (156248845610, [Int.ofNat 414047496032351553653123, Int.ofNat 252274551869041206, Int.negSucc 1515608761060931, Int.ofNat 2133749471347, Int.ofNat 4780673049, Int.negSucc 19516895, Int.ofNat 25258, Int.negSucc 22, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_23 : List (List Int) := (GranvilleLumley.VolterraData1S2.b21.drop 13) ++ (GranvilleLumley.VolterraData1S2.b22.take 13)
@[expose] def lagK_23 : List (List Int) := (GranvilleLumley.VolterraData1S1.b17.drop 54) ++ (GranvilleLumley.VolterraData1S2.b18.take 54)
theorem lagA_23_len : lagA_23.length = 100 := by unfold lagA_23; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S2.b21_len, GranvilleLumley.VolterraData1S2.b22_len]; decide
theorem lagK_23_len : lagK_23.length = 100 := by unfold lagK_23; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S1.b17_len, GranvilleLumley.VolterraData1S2.b18_len]; decide
theorem seg_23 :
    checkActiveLoop weights14 2487 [Int.ofNat 414047496032351553653123, Int.ofNat 252274551869041206, Int.negSucc 1515608761060931, Int.ofNat 2133749471347, Int.ofNat 4780673049, Int.negSucc 19516895, Int.ofNat 25258, Int.negSucc 22, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S2.b23 lagA_23 lagK_23 0 =
    some (162988018050, [Int.ofNat 414060007177547221959923, Int.ofNat 23898316762245136, Int.negSucc 750202819699313, Int.ofNat 2532403435711, Int.negSucc 1770962400, Int.negSucc 6857988, Int.ofNat 19849, Int.negSucc 31, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_24 : List (List Int) := (GranvilleLumley.VolterraData1S2.b22.drop 13) ++ (GranvilleLumley.VolterraData1S2.b23.take 13)
@[expose] def lagK_24 : List (List Int) := (GranvilleLumley.VolterraData1S2.b18.drop 54) ++ (GranvilleLumley.VolterraData1S2.b19.take 54)
theorem lagA_24_len : lagA_24.length = 100 := by unfold lagA_24; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S2.b22_len, GranvilleLumley.VolterraData1S2.b23_len]; decide
theorem lagK_24_len : lagK_24.length = 100 := by unfold lagK_24; simp only [List.length_append, List.length_take, List.length_drop, GranvilleLumley.VolterraData1S2.b18_len, GranvilleLumley.VolterraData1S2.b19_len]; decide
theorem seg_24 :
    checkActiveLoop weights14 2587 [Int.ofNat 414060007177547221959923, Int.ofNat 23898316762245136, Int.negSucc 750202819699313, Int.ofNat 2532403435711, Int.negSucc 1770962400, Int.negSucc 6857988, Int.ofNat 19849, Int.negSucc 31, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S2.b24 lagA_24 lagK_24 0 =
    some (166826970882, [Int.ofNat 414057198766104952421831, Int.negSucc 59684059171453669, Int.negSucc 141175315878256, Int.ofNat 1444315201737, Int.negSucc 3089567957, Int.ofNat 239760, Int.ofNat 6149, Int.negSucc 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

@[expose] def lagA_25 : List (List Int) := ((GranvilleLumley.VolterraData1S2.b23.drop 13).take 27)
@[expose] def lagK_25 : List (List Int) := ((GranvilleLumley.VolterraData1S2.b19.drop 54).take 27)
theorem lagA_25_len : lagA_25.length = 27 := by unfold lagA_25; simp only [List.length_take, List.length_drop, GranvilleLumley.VolterraData1S2.b23_len]; decide
theorem lagK_25_len : lagK_25.length = 27 := by unfold lagK_25; simp only [List.length_take, List.length_drop, GranvilleLumley.VolterraData1S2.b19_len]; decide
theorem seg_25 :
    checkActiveLoop weights14 2687 [Int.ofNat 414057198766104952421831, Int.negSucc 59684059171453669, Int.negSucc 141175315878256, Int.ofNat 1444315201737, Int.negSucc 3089567957, Int.ofNat 239760, Int.ofNat 6149, Int.negSucc 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]
      GranvilleLumley.VolterraData1S2.b25 lagA_25 lagK_25 0 =
    some (47095717383, [Int.ofNat 414055511171944404541091, Int.negSucc 64390919480743953, Int.negSucc 37606570896458, Int.ofNat 1114612970886, Int.negSucc 2997174537, Int.ofNat 1079093, Int.ofNat 4297, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0]) := by
  decide +kernel

end GranvilleLumley.VolterraCert1S2
