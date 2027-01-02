module

public section

namespace GranvilleLumley.VolterraCore


@[expose] def sumIntAux : List Int → Int → Int
  | [], acc => acc
  | x :: xs, acc => sumIntAux xs (acc + x)

@[expose] def sumInt (xs : List Int) : Int :=
  sumIntAux xs 0

@[expose] def zeroRow (len : Nat) : List Int :=
  List.replicate len (0 : Int)

@[expose] def initRow (D : Nat) (S : Int) : List Int :=
  S :: List.replicate D (0 : Int)

@[expose] def rowDefWeightedAux (j m : Nat) : List Int → List Int → List Int → List Nat → Nat → Nat
  | [aD], [raD], [rkD], [wD], acc =>
      acc + wD * (Int.ofNat m * aD - (rkD - raD)).natAbs
  | a :: a1 :: as, ra :: ras, rk :: rks, w :: ws, acc =>
      rowDefWeightedAux j (m + 1) (a1 :: as) ras rks ws
        (acc + w * (Int.ofNat (j * (m + 1)) * a1 + Int.ofNat m * a - (rk - ra)).natAbs)
  | _, _, _, _, acc => acc

@[expose] def checkActiveLoop (w : List Nat) (j : Nat) (prev : List Int)
    (cur lagA lagK : List (List Int)) (cumDef : Nat) : Option (Nat × List Int) :=
  match cur, lagA, lagK with
  | [], _, _ => some (cumDef, prev)
  | rowJ :: restCur, rowA :: restA, rowK :: restK =>
    match decide (rowJ.length = w.length) with
    | false => none
    | true =>
      match rowJ with
      | [] => none
      | a0 :: _ =>
        match decide (a0 = sumInt prev) with
        | false => none
        | true =>
          checkActiveLoop w (j + 1) rowJ restCur restA restK
            (rowDefWeightedAux j 0 rowJ rowA rowK w cumDef)
  | _, _, _ => none

@[expose] def mkFullTable (aNum D : Nat) (S : Int) (active : List (List Int)) : List (List Int) :=
  List.replicate aNum (initRow D S) ++ active

@[expose] def verifyActive (aNum aDen M D : Nat) (S : Int) (w : List Nat) (active : List (List Int)) :
    Option (Nat × List Int) :=
  match decide (active.length + aNum = M) with
  | false => none
  | true =>
    checkActiveLoop w aNum (initRow D S) active
      (mkFullTable aNum D S active)
      (List.replicate (aDen - aNum) (zeroRow (D + 1)) ++ mkFullTable aNum D S active)
      0

@[expose] def evalPolyScaledAux (tauNum tauDen : Nat) : List Int → Int → Nat → Int
  | [], acc, _ => acc
  | c :: cs, acc, powDen =>
    evalPolyScaledAux tauNum tauDen cs
      (acc * Int.ofNat tauNum + c * Int.ofNat (powDen * tauDen))
      (powDen * tauDen)

@[expose] def evalPolyScaled (row : List Int) (tauNum tauDen : Nat) : Int :=
  match row.reverse with
  | [] => 0
  | cD :: rest => evalPolyScaledAux tauNum tauDen rest cD 1

@[expose] def scale80 : Int := Int.ofNat (Nat.shiftLeft 1 80)
@[expose] def weights6 : List Nat := [420, 210, 140, 105, 84, 70, 60]
@[expose] def weights14 : List Nat := [360360, 180180, 120120, 90090, 72072, 60060, 51480, 45045, 40040, 36036, 32760, 30030, 27720, 25740, 24024]

@[expose] def checkBand0Rows (active : List (List Int)) (maxDef : Nat) (minVal : Int) : Bool :=
  match verifyActive 1807 4491 8983 6 scale80 weights6 active with
  | none => false
  | some (cumDef, lastRow) =>
    match decide (cumDef ≤ maxDef) with
    | false => false
    | true =>
      match lastRow with
      | a0 :: _ => decide (minVal ≤ a0)
      | [] => false

@[expose] def checkBand1Rows (active : List (List Int)) (maxDef : Nat) (minScaled maxScaled : Int) : Bool :=
  match verifyActive 187 546 2714 14 scale80 weights14 active with
  | none => false
  | some (cumDef, lastRow) =>
    match decide (cumDef ≤ maxDef) with
    | false => false
    | true =>
      match decide (minScaled ≤ evalPolyScaled lastRow 1781 1807) with
      | false => false
      | true => decide (evalPolyScaled lastRow 1781 1807 ≤ maxScaled)

theorem rowDefWeightedAux_add_core (j m : Nat) (rJ rA rK : List Int) (w : List Nat) (acc : Nat) :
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

theorem checkActiveLoop_acc (w : List Nat) (j : Nat) (prev : List Int)
    (cur lagA lagK : List (List Int)) (acc : Nat) :
    checkActiveLoop w j prev cur lagA lagK acc =
      match checkActiveLoop w j prev cur lagA lagK 0 with
      | none => none
      | some (d, last) => some (acc + d, last) := by
  induction cur generalizing j prev lagA lagK acc with
  | nil => simp [checkActiveLoop]
  | cons rowJ restCur ih =>
    cases lagA with
    | nil => simp [checkActiveLoop]
    | cons rowA restA =>
      cases lagK with
      | nil => simp [checkActiveLoop]
      | cons rowK restK =>
        simp only [checkActiveLoop]
        cases decide (rowJ.length = w.length) with
        | false => rfl
        | true =>
          dsimp only
          cases rowJ with
          | nil => rfl
          | cons a0 rest =>
            dsimp only
            cases decide (a0 = sumInt prev) with
            | false => rfl
            | true =>
              dsimp only
              rw [rowDefWeightedAux_add_core j 0 (a0 :: rest) rowA rowK w acc]
              rw [ih (j + 1) (a0 :: rest) restA restK (acc + rowDefWeightedAux j 0 (a0 :: rest) rowA rowK w 0)]
              rw [ih (j + 1) (a0 :: rest) restA restK (rowDefWeightedAux j 0 (a0 :: rest) rowA rowK w 0)]
              cases checkActiveLoop w (j + 1) (a0 :: rest) restCur restA restK 0 with
              | none => rfl
              | some p => simp [Nat.add_assoc]

theorem checkActiveLoop_append_core (w : List Nat) (j : Nat) (prev : List Int)
    (cur1 cur2 lagA1 lagA2 lagK1 lagK2 : List (List Int))
    (acc d1 : Nat) (mid : List Int)
    (hA : lagA1.length = cur1.length) (hK : lagK1.length = cur1.length)
    (h1 : checkActiveLoop w j prev cur1 lagA1 lagK1 acc = some (d1, mid)) :
    checkActiveLoop w j prev (cur1 ++ cur2) (lagA1 ++ lagA2) (lagK1 ++ lagK2) acc =
      checkActiveLoop w (j + cur1.length) mid cur2 lagA2 lagK2 d1 := by
  induction cur1 generalizing j prev lagA1 lagK1 acc with
  | nil =>
    cases lagA1 with
    | cons _ _ => simp at hA
    | nil =>
      cases lagK1 with
      | cons _ _ => simp at hK
      | nil =>
        simp only [checkActiveLoop, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        simp
  | cons rowJ restCur ih =>
    cases lagA1 with
    | nil => simp at hA
    | cons rowA restA =>
      cases lagK1 with
      | nil => simp at hK
      | cons rowK restK =>
        simp only [List.cons_append, checkActiveLoop] at h1 ⊢
        cases hlen : decide (rowJ.length = w.length) with
        | false => rw [hlen] at h1; simp at h1
        | true =>
          rw [hlen] at h1
          dsimp only at h1 ⊢
          cases rowJ with
          | nil => simp at h1
          | cons a0 rest =>
            dsimp only at h1 ⊢
            cases ha0 : decide (a0 = sumInt prev) with
            | false => rw [ha0] at h1; simp at h1
            | true =>
              rw [ha0] at h1
              dsimp only at h1 ⊢
              have hih := ih (j + 1) (a0 :: rest) restA restK
                (rowDefWeightedAux j 0 (a0 :: rest) rowA rowK w acc)
                (by simpa using hA) (by simpa using hK) h1
              simpa [Nat.add_assoc, Nat.add_comm 1] using hih

theorem checkActiveLoop_step_chunk (w : List Nat) (j : Nat) (prev : List Int)
    (cur1 cur2 lagA1 lagA2 lagK1 lagK2 : List (List Int))
    (acc d1 : Nat) (mid : List Int) (len1 jNext accNext : Nat)
    (hLenC : cur1.length = len1) (hLenA : lagA1.length = len1) (hLenK : lagK1.length = len1)
    (hJ : j + len1 = jNext) (hAcc : acc + d1 = accNext)
    (h1 : checkActiveLoop w j prev cur1 lagA1 lagK1 0 = some (d1, mid)) :
    checkActiveLoop w j prev (cur1 ++ cur2) (lagA1 ++ lagA2) (lagK1 ++ lagK2) acc =
      checkActiveLoop w jNext mid cur2 lagA2 lagK2 accNext := by
  have h1' : checkActiveLoop w j prev cur1 lagA1 lagK1 acc = some (accNext, mid) := by
    rw [checkActiveLoop_acc, h1]
    dsimp only
    rw [hAcc]
  have hres := checkActiveLoop_append_core w j prev cur1 cur2 lagA1 lagA2 lagK1 lagK2 acc accNext mid
    (hLenA.trans hLenC.symm) (hLenK.trans hLenC.symm) h1'
  rwa [hLenC, hJ] at hres

theorem list_split_3 {α : Type} (xs : List α) (a b : Nat) :
    xs = xs.take a ++ (xs.drop a).take b ++ xs.drop (a + b) := by
  rw [List.append_assoc]
  have h1 : (xs.drop a).take b ++ xs.drop (a + b) = xs.drop a := by
    have hd : (xs.drop a).drop b = xs.drop (a + b) := List.drop_drop
    rw [← hd, List.take_append_drop]
  rw [h1, List.take_append_drop]

end GranvilleLumley.VolterraCore
