import PEqualNP.Defs
namespace TwoPaid9815
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
def inc (x y : Nat) : Bool := (x &&& y) == x
def phase (t : Fin 4) : Bool × Bool :=
  let high := !(decide (2 ≤ t.val))
  let low := !(decide (3 ≤ t.val) || (decide (1 ≤ t.val) && high))
  (high,low)
theorem same : ∀ s t : Fin 4, s ≤ t →
    (phase s).1 ≤ (phase t).1 → (phase s).2 ≤ (phase t).2 → s=t := by decide +kernel
def mask (s : Bool) : Fin 36 → Nat :=
  if s then ![0,10,22,30,40,42,49,55,57,59,62,63,69,79,87,88,90,93,94,95,98,103,106,109,111,115,117,118,119,120,121,122,123,125,126,127] else ![0,10,22,30,44,46,49,55,59,61,62,63,66,69,71,74,79,86,87,88,90,93,94,95,109,110,111,115,117,119,121,123,124,125,126,127]
def tag (s : Bool) : Fin 36 → Fin 64 :=
  if s then ![0,9,6,22,5,13,10,14,26,11,7,15,36,35,38,48,50,52,25,54,40,44,41,37,45,42,19,28,46,21,49,56,58,53,29,63] else ![0,17,40,25,5,13,34,42,22,28,21,29,48,3,11,49,19,56,41,36,52,26,44,27,7,14,15,50,35,43,38,54,37,39,53,63]
def level (s : Bool) : Fin 36 → Fin 4 :=
  if s then ![0,0,0,1,0,0,0,0,1,2,2,2,0,1,0,0,1,0,2,3,0,0,1,0,2,0,1,1,2,1,2,2,3,2,3,3] else ![0,0,0,1,0,1,0,0,1,1,2,2,0,0,1,0,2,0,2,0,1,1,2,3,0,2,3,0,0,2,0,1,0,2,3,3]
def idx (s : Bool) : Fin 128 → Fin 36 :=
  if s then ![0,1,12,13,20,22,21,24,6,9,26,35,25,32,28,35,15,16,17,19,31,31,35,35,30,32,33,35,32,32,35,35,4,5,23,24,22,22,24,24,8,9,33,35,32,32,35,35,29,31,33,35,31,31,35,35,30,32,33,35,32,32,35,35,2,3,14,19,27,34,28,35,7,11,28,35,28,35,28,35,18,18,19,19,34,34,35,35,35,35,35,35,35,35,35,35,10,10,35,35,34,34,35,35,11,11,35,35,35,35,35,35,34,34,35,35,34,34,35,35,35,35,35,35,35,35,35,35] else ![0,1,13,16,12,15,14,16,6,8,28,35,27,31,29,35,19,20,21,23,20,20,23,23,30,31,33,35,31,31,35,35,4,5,24,26,25,25,26,26,9,11,33,35,35,35,35,35,32,34,33,35,34,34,35,35,33,35,33,35,35,35,35,35,2,3,18,23,17,22,18,23,7,11,29,35,29,35,29,35,22,22,23,23,22,22,23,23,35,35,35,35,35,35,35,35,10,10,35,35,34,34,35,35,11,11,35,35,35,35,35,35,34,34,35,35,34,34,35,35,35,35,35,35,35,35,35,35]
def board (s : Bool) (x : Fin 128) : Nat :=
  (if x.val.testBit 0 then (if s then 10 else 10) else 0) |||
  (if x.val.testBit 1 then (if s then 69 else 69) else 0) |||
  (if x.val.testBit 2 then (if s then 98 else 66) else 0) |||
  (if x.val.testBit 3 then (if s then 49 else 49) else 0) |||
  (if x.val.testBit 4 then (if s then 88 else 88) else 0) |||
  (if x.val.testBit 5 then (if s then 40 else 44) else 0) |||
  (if x.val.testBit 6 then (if s then 22 else 22) else 0)

theorem raw : ∀ s x, mask s (idx s x) = board s x := by decide +kernel
def pairOK (s : Bool) (i j : Fin 36) : Bool :=
  let a := mask s i; let b := mask s j; let u := tag s i; let v := tag s j
  (!inc u.val v.val || inc a b) &&
  (!inc a b || (decide (level s i ≤ level s j) && (decide (level s i < level s j) || inc u.val v.val)))
private theorem testfalse0 : ∀ j, pairOK false 0 j = true := by decide +kernel
private theorem testfalse1 : ∀ j, pairOK false 1 j = true := by decide +kernel
private theorem testfalse2 : ∀ j, pairOK false 2 j = true := by decide +kernel
private theorem testfalse3 : ∀ j, pairOK false 3 j = true := by decide +kernel
private theorem testfalse4 : ∀ j, pairOK false 4 j = true := by decide +kernel
private theorem testfalse5 : ∀ j, pairOK false 5 j = true := by decide +kernel
private theorem testfalse6 : ∀ j, pairOK false 6 j = true := by decide +kernel
private theorem testfalse7 : ∀ j, pairOK false 7 j = true := by decide +kernel
private theorem testfalse8 : ∀ j, pairOK false 8 j = true := by decide +kernel
private theorem testfalse9 : ∀ j, pairOK false 9 j = true := by decide +kernel
private theorem testfalse10 : ∀ j, pairOK false 10 j = true := by decide +kernel
private theorem testfalse11 : ∀ j, pairOK false 11 j = true := by decide +kernel
private theorem testfalse12 : ∀ j, pairOK false 12 j = true := by decide +kernel
private theorem testfalse13 : ∀ j, pairOK false 13 j = true := by decide +kernel
private theorem testfalse14 : ∀ j, pairOK false 14 j = true := by decide +kernel
private theorem testfalse15 : ∀ j, pairOK false 15 j = true := by decide +kernel
private theorem testfalse16 : ∀ j, pairOK false 16 j = true := by decide +kernel
private theorem testfalse17 : ∀ j, pairOK false 17 j = true := by decide +kernel
private theorem testfalse18 : ∀ j, pairOK false 18 j = true := by decide +kernel
private theorem testfalse19 : ∀ j, pairOK false 19 j = true := by decide +kernel
private theorem testfalse20 : ∀ j, pairOK false 20 j = true := by decide +kernel
private theorem testfalse21 : ∀ j, pairOK false 21 j = true := by decide +kernel
private theorem testfalse22 : ∀ j, pairOK false 22 j = true := by decide +kernel
private theorem testfalse23 : ∀ j, pairOK false 23 j = true := by decide +kernel
private theorem testfalse24 : ∀ j, pairOK false 24 j = true := by decide +kernel
private theorem testfalse25 : ∀ j, pairOK false 25 j = true := by decide +kernel
private theorem testfalse26 : ∀ j, pairOK false 26 j = true := by decide +kernel
private theorem testfalse27 : ∀ j, pairOK false 27 j = true := by decide +kernel
private theorem testfalse28 : ∀ j, pairOK false 28 j = true := by decide +kernel
private theorem testfalse29 : ∀ j, pairOK false 29 j = true := by decide +kernel
private theorem testfalse30 : ∀ j, pairOK false 30 j = true := by decide +kernel
private theorem testfalse31 : ∀ j, pairOK false 31 j = true := by decide +kernel
private theorem testfalse32 : ∀ j, pairOK false 32 j = true := by decide +kernel
private theorem testfalse33 : ∀ j, pairOK false 33 j = true := by decide +kernel
private theorem testfalse34 : ∀ j, pairOK false 34 j = true := by decide +kernel
private theorem testfalse35 : ∀ j, pairOK false 35 j = true := by decide +kernel
private theorem testtrue0 : ∀ j, pairOK true 0 j = true := by decide +kernel
private theorem testtrue1 : ∀ j, pairOK true 1 j = true := by decide +kernel
private theorem testtrue2 : ∀ j, pairOK true 2 j = true := by decide +kernel
private theorem testtrue3 : ∀ j, pairOK true 3 j = true := by decide +kernel
private theorem testtrue4 : ∀ j, pairOK true 4 j = true := by decide +kernel
private theorem testtrue5 : ∀ j, pairOK true 5 j = true := by decide +kernel
private theorem testtrue6 : ∀ j, pairOK true 6 j = true := by decide +kernel
private theorem testtrue7 : ∀ j, pairOK true 7 j = true := by decide +kernel
private theorem testtrue8 : ∀ j, pairOK true 8 j = true := by decide +kernel
private theorem testtrue9 : ∀ j, pairOK true 9 j = true := by decide +kernel
private theorem testtrue10 : ∀ j, pairOK true 10 j = true := by decide +kernel
private theorem testtrue11 : ∀ j, pairOK true 11 j = true := by decide +kernel
private theorem testtrue12 : ∀ j, pairOK true 12 j = true := by decide +kernel
private theorem testtrue13 : ∀ j, pairOK true 13 j = true := by decide +kernel
private theorem testtrue14 : ∀ j, pairOK true 14 j = true := by decide +kernel
private theorem testtrue15 : ∀ j, pairOK true 15 j = true := by decide +kernel
private theorem testtrue16 : ∀ j, pairOK true 16 j = true := by decide +kernel
private theorem testtrue17 : ∀ j, pairOK true 17 j = true := by decide +kernel
private theorem testtrue18 : ∀ j, pairOK true 18 j = true := by decide +kernel
private theorem testtrue19 : ∀ j, pairOK true 19 j = true := by decide +kernel
private theorem testtrue20 : ∀ j, pairOK true 20 j = true := by decide +kernel
private theorem testtrue21 : ∀ j, pairOK true 21 j = true := by decide +kernel
private theorem testtrue22 : ∀ j, pairOK true 22 j = true := by decide +kernel
private theorem testtrue23 : ∀ j, pairOK true 23 j = true := by decide +kernel
private theorem testtrue24 : ∀ j, pairOK true 24 j = true := by decide +kernel
private theorem testtrue25 : ∀ j, pairOK true 25 j = true := by decide +kernel
private theorem testtrue26 : ∀ j, pairOK true 26 j = true := by decide +kernel
private theorem testtrue27 : ∀ j, pairOK true 27 j = true := by decide +kernel
private theorem testtrue28 : ∀ j, pairOK true 28 j = true := by decide +kernel
private theorem testtrue29 : ∀ j, pairOK true 29 j = true := by decide +kernel
private theorem testtrue30 : ∀ j, pairOK true 30 j = true := by decide +kernel
private theorem testtrue31 : ∀ j, pairOK true 31 j = true := by decide +kernel
private theorem testtrue32 : ∀ j, pairOK true 32 j = true := by decide +kernel
private theorem testtrue33 : ∀ j, pairOK true 33 j = true := by decide +kernel
private theorem testtrue34 : ∀ j, pairOK true 34 j = true := by decide +kernel
private theorem testtrue35 : ∀ j, pairOK true 35 j = true := by decide +kernel
theorem checked (s : Bool) (i j : Fin 36) : pairOK s i j = true := by
  cases s
  · fin_cases i <;> first
      | exact testfalse0 j
      | exact testfalse1 j
      | exact testfalse2 j
      | exact testfalse3 j
      | exact testfalse4 j
      | exact testfalse5 j
      | exact testfalse6 j
      | exact testfalse7 j
      | exact testfalse8 j
      | exact testfalse9 j
      | exact testfalse10 j
      | exact testfalse11 j
      | exact testfalse12 j
      | exact testfalse13 j
      | exact testfalse14 j
      | exact testfalse15 j
      | exact testfalse16 j
      | exact testfalse17 j
      | exact testfalse18 j
      | exact testfalse19 j
      | exact testfalse20 j
      | exact testfalse21 j
      | exact testfalse22 j
      | exact testfalse23 j
      | exact testfalse24 j
      | exact testfalse25 j
      | exact testfalse26 j
      | exact testfalse27 j
      | exact testfalse28 j
      | exact testfalse29 j
      | exact testfalse30 j
      | exact testfalse31 j
      | exact testfalse32 j
      | exact testfalse33 j
      | exact testfalse34 j
      | exact testfalse35 j
  · fin_cases i <;> first
      | exact testtrue0 j
      | exact testtrue1 j
      | exact testtrue2 j
      | exact testtrue3 j
      | exact testtrue4 j
      | exact testtrue5 j
      | exact testtrue6 j
      | exact testtrue7 j
      | exact testtrue8 j
      | exact testtrue9 j
      | exact testtrue10 j
      | exact testtrue11 j
      | exact testtrue12 j
      | exact testtrue13 j
      | exact testtrue14 j
      | exact testtrue15 j
      | exact testtrue16 j
      | exact testtrue17 j
      | exact testtrue18 j
      | exact testtrue19 j
      | exact testtrue20 j
      | exact testtrue21 j
      | exact testtrue22 j
      | exact testtrue23 j
      | exact testtrue24 j
      | exact testtrue25 j
      | exact testtrue26 j
      | exact testtrue27 j
      | exact testtrue28 j
      | exact testtrue29 j
      | exact testtrue30 j
      | exact testtrue31 j
      | exact testtrue32 j
      | exact testtrue33 j
      | exact testtrue34 j
      | exact testtrue35 j
end TwoPaid9815
