module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Choose.Basic


@[expose] public section

namespace GranvilleLumley.CertData

def certDenom : Int := 10000000000000
def certL : Int := 27720

def RPolys : List (List Int) := [
  [10000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10000000000000, -5000000198124, 1249999966734, -416663997455, 156224590026, -62365568120, 25603521527, -10233338444, 3569884269, -902124008, 116063507],
  [5945348799912, -3333333385630, 555555608180, -123456739809, 30863648000, -8227575678, 2277046062, -634350511, 165113912, -33909334, 3816357],
  [3068528071461, -2499999961181, 937499993016, -260416281904, 74866098007, -22767014425, 7288471642, -2373865814, 714204321, -164111743, 19936452],
  [1303195539832, -1189069738593, 452240307684, -97335734924, 20773075601, -4557622977, 1031973466, -238337723, 53129312, -9775136, 1027084],
  [486083843626, -511421334616, 250951768926, -79966828805, 20846230930, -5273517480, 1360226235, -358969601, 90978491, -18581417, 2099416],
  [162295915705, -186170787345, 98231464265, -30890628092, 6785969697, -1368971592, 271229991, -53776141, 10371623, -1704411, 166286],
  [49109249986, -60760479153, 35761362495, -13436434638, 3758607426, -896907234, 202959495, -45394878, 9793091, -1765714, 183919],
  [13701174795, -18032879231, 11344647873, -4478546385, 1231283366, -260237542, 49419281, -8957679, 1551618, -231553, 21095],
  [3547245638, -4910925033, 3283570115, -1410949902, 441730646, -110503255, 24134640, -4924991, 945782, -153395, 14812],
  [860185057, -1245561476, 876292728, -396885831, 128845369, -31756674, 6346147, -1131199, 185525, -25967, 2246],
  [196495925, -295603962, 216938694, -103262418, 35848596, -9751608, 2210510, -442415, 80150, -12131, 1107],
  [42502448, -66168249, 50451134, -25056280, 9077960, -2540808, 569789, -106883, 17554, -2397, 202],
  [8744470, -14035594, 11058548, -5691804, 2148884, -634887, 153792, -31801, 5729, -843, 75],
  [1716569, -2833670, 2300057, -1223361, 478772, -146569, 36358, -7474, 1290, -179, 15],
  [321808, -546704, 455691, -249373, 100623, -31891, 8269, -1807, 336, -50, 4],
  [56906, -113812, 56906, 0, 0, 0, 0, 0, 0, 0, 0]
]

def WPolys : List (List Int) := [
  [9999999500000, -4999999981925, 2499998779932, -1249975292275, 624766233691, -311258239817, 152176288816, -69415694078, 26534326747, -7107408950, 947654527],
  [6666666166668, -2222222221942, 740740721876, -246913200431, 82300968130, -27416219834, 9085219173, -2924979758, 848299214, -187286840, 22033746],
  [4999999500002, 1249999747688, -937499781544, 442705160526, -188772353269, 78293438655, -32122095822, 12658235534, -4350545253, 1087311443, -138888257],
  [5621859729703, 208961080126, -264014440147, 102185530467, -32782110242, 9845145496, -2872767478, 814611941, -212208294, 43374928, -4857871],
  [5643823088629, -107304114030, 122050637795, -72424872105, 30514859423, -11368161921, 4038903131, -1379261438, 422160044, -97408616, 11832156],
  [5608287663068, 1938686305, 14648825066, -14664797103, 5744382188, -1756894317, 484283322, -125676064, 29894953, -5682281, 606018],
  [5614581291155, 3655049036, -7163396100, 5980855004, -3010770061, 1138644375, -377422455, 115954454, -31972509, 6808236, -784151],
  [5614894256984, -734237521, 189278980, 521517401, -465295913, 179322574, -52368508, 13330144, -3012382, 542903, -55612]
]

def polyAdd (p q : List Int) : List Int :=
  match p, q with
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polySub (p q : List Int) : List Int :=
  match p, q with
  | [], q => q.map (- ·)
  | p, [] => p
  | a :: ps, b :: qs => (a - b) :: polySub ps qs

def polyScale (c : Int) (p : List Int) : List Int :=
  p.map (c * ·)

def polyMul (p q : List Int) : List Int :=
  match p with
  | [] => []
  | a :: ps => polyAdd (polyScale a q) (0 :: polyMul ps q)

def polyDerivAux (idx : Nat) : List Int → List Int
  | [] => []
  | a :: rest => (Int.ofNat idx * a) :: polyDerivAux (idx + 1) rest

def polyDeriv : List Int → List Int
  | [] => []
  | _ :: rest => polyDerivAux 1 rest

def polyIntScaledAux (L : Int) (idx : Nat) : List Int → List Int
  | [] => []
  | a :: rest => ((L / Int.ofNat idx) * a) :: polyIntScaledAux L (idx + 1) rest

def polyIntScaled (L : Int) (p : List Int) : List Int :=
  0 :: polyIntScaledAux L 1 p

def polySum (p : List Int) : Int :=
  p.foldl (· + ·) 0

def polyGet (p : List Int) (i : Nat) : Int :=
  p.getD i 0

def bernCoeff (p : List Int) (D i : Nat) : Int :=
  (List.range (i + 1)).foldl (fun acc j =>
    acc + Int.ofNat (Nat.choose (D - j) (i - j)) * polyGet p j) 0

def allBernNonneg (p : List Int) : Bool :=
  let D := p.length - 1
  (List.range (D + 1)).all (fun i => decide (0 ≤ bernCoeff p D i))

def getR (k : Nat) : List Int := RPolys.getD k []
def getW (m : Nat) : List Int := WPolys.getD m []

def checkRCont : Bool :=
  (List.range 17).all (fun k => decide (polySum (getR k) = polyGet (getR (k + 1)) 0)) &&
  decide (polySum (getR 17) = 0) &&
  decide (getR 0 = [certDenom, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) &&
  decide (getR 1 = [certDenom, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])

def checkRPiece (k : Nat) : Bool :=
  let pk := getR k
  let pkm1 := getR (k - 1)
  let pkm2 := getR (k - 2)
  let ikm2 := polyIntScaled certL pkm2
  let ikm2_1 := polySum ikm2
  let ikm1_1 := polySum (polyIntScaled certL pkm1)
  let ik := polyIntScaled certL pk
  let lhs := polyAdd (polySub [ikm2_1 + ikm1_1] ikm2) ik
  let rhs := polyScale certL (polyMul [Int.ofNat k, 1] pk)
  let fk := polySub lhs rhs
  let negd := polyScale (-1) (polyDeriv pk)
  allBernNonneg pk && allBernNonneg negd && allBernNonneg fk

def checkAllR : Bool :=
  checkRCont && (List.range 16).all (fun i => checkRPiece (i + 2))

def cumWScaled (m : Nat) : Int :=
  (List.range m).foldl (fun acc j => acc + polySum (polyIntScaled certL (getW j))) 0

def checkWCont : Bool :=
  (List.range 7).all (fun m => decide (polySum (getW m) = polyGet (getW (m + 1)) 0))

def checkWPiece (m : Nat) : Bool :=
  let pm := getW m
  let k := m + 2
  let posOk := allBernNonneg pm
  if m < 2 then
    let q := polySub [2 * certDenom] (polyMul [Int.ofNat k, 1] pm)
    posOk && allBernNonneg q
  else
    let lhs := polyAdd [2 * certL * certDenom + cumWScaled (m - 2)] (polyIntScaled certL (getW (m - 2)))
    let rhs := polyScale certL (polyMul [Int.ofNat k, 1] pm)
    let gk := polySub lhs rhs
    posOk && allBernNonneg gk

def checkAllW : Bool :=
  checkWCont && (List.range 8).all checkWPiece

theorem checkAllR_true : checkAllR = true := by decide +kernel
theorem checkAllW_true : checkAllW = true := by decide +kernel

def ratPolyAdd (p q : List Rat) : List Rat :=
  match p, q with
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: ratPolyAdd ps qs

def ratPolyScale (c : Rat) (p : List Rat) : List Rat :=
  p.map (c * ·)

def ratPolyMul (p q : List Rat) : List Rat :=
  match p with
  | [] => []
  | a :: ps => ratPolyAdd (ratPolyScale a q) (0 :: ratPolyMul ps q)

def ratPolyComposeLin (p : List Rat) (a0 b0 : Rat) : List Rat :=
  let lin : List Rat := [a0, b0]
  (p.foldl (fun (acc, pw) c => (ratPolyAdd acc (ratPolyScale c pw), ratPolyMul pw lin)) ([], [1])).1

def ratPolyInt01 (p : List Rat) : Rat :=
  (p.foldl (fun (acc, idx) c => (acc + c / (idx : Rat), idx + 1)) (0, 1)).1

def ratPolyEval (p : List Rat) (u : Rat) : Rat :=
  p.foldr (fun c acc => c + u * acc) 0

def toRatPoly (p : List Int) : List Rat :=
  p.map (fun a : Int => Rat.divInt a certDenom)

def segIntegral (u th va vb : Rat) (kw : Nat) (kr : Int) : Rat :=
  if kr < 0 then 0
  else
    let dv := vb - va
    let aw := 2 * va - ((kw + 2 : Nat) : Rat)
    let bw := 2 * dv
    let ar := 2 * (u - va) / th - (kr : Rat)
    let br := -2 * dv / th
    let pw := ratPolyComposeLin (toRatPoly (getW kw)) aw bw
    let pr := ratPolyComposeLin (toRatPoly (getR kr.toNat)) ar br
    dv * ratPolyInt01 (ratPolyMul pw pr)

def segsG1 : List (Rat × Rat × Nat × Int) := [
  ((1 : ℚ), (239 / 200 : ℚ), 0, 4),
  ((239 / 200 : ℚ), (1117 / 800 : ℚ), 0, 3),
  ((1117 / 800 : ℚ), (3 / 2 : ℚ), 0, 2),
  ((3 / 2 : ℚ), (639 / 400 : ℚ), 1, 2),
  ((639 / 400 : ℚ), (1439 / 800 : ℚ), 1, 1),
  ((1439 / 800 : ℚ), (2 : ℚ), 1, 0)
]

def segsG2 : List (Rat × Rat × Nat × Int) := [
  ((1 : ℚ), (3 / 2 : ℚ), 0, -1),
  ((3 / 2 : ℚ), (121487 / 64400 : ℚ), 1, -1),
  ((121487 / 64400 : ℚ), (2 : ℚ), 1, 17),
  ((2 : ℚ), (265031 / 128800 : ℚ), 2, 17),
  ((265031 / 128800 : ℚ), (17943 / 8050 : ℚ), 2, 16),
  ((17943 / 8050 : ℚ), (61829 / 25760 : ℚ), 2, 15),
  ((61829 / 25760 : ℚ), (5 / 2 : ℚ), 2, 14),
  ((5 / 2 : ℚ), (165601 / 64400 : ℚ), 3, 14),
  ((165601 / 64400 : ℚ), (353259 / 128800 : ℚ), 3, 13),
  ((353259 / 128800 : ℚ), (93829 / 32200 : ℚ), 3, 12),
  ((93829 / 32200 : ℚ), (3 : ℚ), 3, 11),
  ((3 : ℚ), (397373 / 128800 : ℚ), 4, 11),
  ((397373 / 128800 : ℚ), (41943 / 12880 : ℚ), 4, 10),
  ((41943 / 12880 : ℚ), (441487 / 128800 : ℚ), 4, 9),
  ((441487 / 128800 : ℚ), (7 / 2 : ℚ), 4, 8),
  ((7 / 2 : ℚ), (57943 / 16100 : ℚ), 5, 8),
  ((57943 / 16100 : ℚ), (485601 / 128800 : ℚ), 5, 7),
  ((485601 / 128800 : ℚ), (253829 / 64400 : ℚ), 5, 6),
  ((253829 / 64400 : ℚ), (4 : ℚ), 5, 5),
  ((4 : ℚ), (105943 / 25760 : ℚ), 6, 5),
  ((105943 / 25760 : ℚ), (137943 / 32200 : ℚ), 6, 4),
  ((137943 / 32200 : ℚ), (573829 / 128800 : ℚ), 6, 3),
  ((573829 / 128800 : ℚ), (9 / 2 : ℚ), 6, 2),
  ((9 / 2 : ℚ), (297943 / 64400 : ℚ), 7, 2),
  ((297943 / 64400 : ℚ), (617943 / 128800 : ℚ), 7, 1),
  ((617943 / 128800 : ℚ), (800 / 161 : ℚ), 7, 0)
]

def th1Rat : Rat := 161 / 400
def r2Rat : Rat := 137 / 400
def u2Rat : Rat := 800 / 161

def evalRPiece (k : Nat) (s : Rat) : Rat :=
  ratPolyEval (toRatPoly (getR k)) (2 * s - (k : Rat))

def certG1Rat : Rat :=
  (evalRPiece 9 (2 / th1Rat) + segsG1.foldl (fun acc s => acc + segIntegral 2 th1Rat s.1 s.2.1 s.2.2.1 s.2.2.2) 0) / th1Rat

def certG2Rat : Rat :=
  (segsG2.foldl (fun acc s => acc + segIntegral u2Rat r2Rat s.1 s.2.1 s.2.2.1 s.2.2.2) 0) / r2Rat

def checkCertProd : Bool :=
  let g1 := certG1Rat
  let g2 := certG2Rat
  let p := g1 * g2
  decide ((0 : Int) < g1.num) &&
  decide ((0 : Int) < g2.num) &&
  decide ((10819963 : Int) * (p.den : Int) < 10000000 * p.num)

theorem checkCertProd_true : checkCertProd = true := by decide +kernel

def checkSegItem (u th : Rat) (s : Rat × Rat × Nat × Int) : Bool :=
  let va := s.1
  let vb := s.2.1
  let kw := s.2.2.1
  let kr := s.2.2.2
  decide (va ≤ vb) &&
  decide (kw < 8) &&
  decide (((kw + 2 : Nat) : Rat) / 2 ≤ va) &&
  decide (vb ≤ ((kw + 3 : Nat) : Rat) / 2) &&
  if kr < 0 then
    decide (9 ≤ (u - vb) / th)
  else
    decide (kr < 18) &&
    decide ((kr : Rat) / 2 ≤ (u - vb) / th) &&
    decide ((u - va) / th ≤ ((kr + 1 : Int) : Rat) / 2)

def checkSegChain : Rat → Rat → List (Rat × Rat × Nat × Int) → Bool
  | cur, target, [] => decide (cur = target)
  | cur, target, s :: rest => decide (s.1 = cur) && checkSegChain s.2.1 target rest

def checkSegsG1 : Bool :=
  checkSegChain 1 2 segsG1 && segsG1.all (checkSegItem 2 th1Rat)

def checkSegsG2 : Bool :=
  checkSegChain 1 u2Rat segsG2 && segsG2.all (checkSegItem u2Rat r2Rat)

theorem checkSegsG1_true : checkSegsG1 = true := by decide +kernel
theorem checkSegsG2_true : checkSegsG2 = true := by decide +kernel

end GranvilleLumley.CertData
