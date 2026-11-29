import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17233
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover PEqualNP.ReadK

def pref (a b : Fin 14) (D : Circuit) : Circuit := ⟨⟨.or,[a.val,b.val]⟩ :: D.gates,D.output⟩
def inc (x : Fin 14 → Bool) : Prop := ∃ p l : Fin 7,
  (p=l ∨ p=l+1 ∨ p=l+3) ∧ x (Fin.castAdd 7 p)=true ∧ x (Fin.natAdd 7 l)=true
def correct (a b : Fin 14) (D : Circuit) := ∀ x : Fin 14 → Bool,
  D.eval (List.ofFn x ++ [x a || x b]) = true ↔ inc x
def marked (a b : Fin 14) (D : Circuit) (t : Bool) :=
  ((linearParts D (fun w => w == (if t then 7 else 0) || w == 14 &&
    (a.val == (if t then 7 else 0) || b.val == (if t then 7 else 0)))
    ((List.range 14).map (fun i => i == 0 || i == 7) ++
     [a.val == 0 || a.val == 7 || (b.val == 0 || b.val == 7)])).getD D.output (false,false)).2


def chosenPair (a b : Fin 14) := (365118556550 : Nat).testBit (14*a.val+b.val)
def nice (D : Circuit) : Prop := IsAO2 15 D ∧ ∀ i : Fin D.size, opnd D i.val 0 ≠ opnd D i.val 1
instance (D : Circuit) : Decidable (nice D) := inferInstanceAs (Decidable (IsAO2 15 D ∧ ∀ i : Fin D.size, _))
theorem rescue (x p q : Bool) : ((x || p) && (x || q)) = (x || (p && q)) := by cases x <;> cases p <;> cases q <;> decide
theorem leftOr (x y z : Bool) : ((x || y) && z) = ((x && z) || (y && z)) := by cases x <;> cases y <;> cases z <;> decide
theorem rightOr (x y z : Bool) : (x && (y || z)) = ((x && y) || (x && z)) := by cases x <;> cases y <;> cases z <;> decide
def edgeList : List (Fin 7 × Fin 7) := [(0,0),(1,0),(3,0),(1,1),(2,1),(4,1),(2,2),(3,2),(5,2),(3,3),(4,3),(6,3),(0,4),(4,4),(5,4),(1,5),(5,5),(6,5),(0,6),(2,6),(6,6)]
theorem edgeCorrect (x : Fin 14 → Bool) :
    (edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2))) = true ↔ inc x := by
  have mem : ∀ a b : Fin 7, (a,b) ∈ edgeList ↔ (a=b ∨ a=b+1 ∨ a=b+3) := by decide
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,h,k⟩
    exact ⟨a,b,(mem a b).mp h,by simpa using k⟩
  · rintro ⟨a,b,h,ha,hb⟩
    exact ⟨(a,b),(mem a b).mpr h,Bool.and_eq_true_iff.mpr ⟨ha,hb⟩⟩

def low01 : Circuit := ⟨[⟨.or,[14,3]⟩,⟨.and,[7,15]⟩,⟨.or,[1,2]⟩,⟨.or,[17,4]⟩,⟨.and,[8,18]⟩,⟨.or,[2,3]⟩,⟨.or,[20,5]⟩,⟨.and,[9,21]⟩,⟨.or,[3,4]⟩,⟨.or,[23,6]⟩,⟨.and,[10,24]⟩,⟨.or,[0,4]⟩,⟨.or,[26,5]⟩,⟨.and,[11,27]⟩,⟨.or,[1,5]⟩,⟨.or,[29,6]⟩,⟨.and,[12,30]⟩,⟨.or,[0,2]⟩,⟨.or,[32,6]⟩,⟨.and,[13,33]⟩,⟨.or,[16,19]⟩,⟨.or,[35,22]⟩,⟨.or,[36,25]⟩,⟨.or,[37,28]⟩,⟨.or,[38,31]⟩,⟨.or,[39,34]⟩],40⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem low01Correct : correct 0 1 low01 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : low01.eval (List.ofFn x ++ [x 0 || x 1]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = (((((((x 7 && ((x 0 || x 1) || x 3)) || (x 8 && ((x 1 || x 2) || x 4))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 0 || x 2) || x 6))) := by
      change (Circuit.eval low01 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 0 || x 1]) = _
      simp [low01,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      simp only [Bool.or_false, rescue, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem low01Tests : low01.size = 26 ∧ nice low01 ∧ chosenPair 0 1 = true ∧
    ∀ t : Bool, marked 0 1 low01 t = true := by decide +kernel

def high01 : Circuit := ⟨[⟨.or,[14,3]⟩,⟨.and,[7,15]⟩,⟨.or,[1,2]⟩,⟨.or,[17,4]⟩,⟨.or,[16,8]⟩,⟨.or,[16,18]⟩,⟨.and,[19,20]⟩,⟨.or,[2,3]⟩,⟨.or,[22,5]⟩,⟨.and,[9,23]⟩,⟨.or,[3,4]⟩,⟨.or,[25,6]⟩,⟨.and,[10,26]⟩,⟨.or,[0,4]⟩,⟨.or,[28,5]⟩,⟨.and,[11,29]⟩,⟨.or,[1,5]⟩,⟨.or,[31,6]⟩,⟨.and,[12,32]⟩,⟨.or,[0,2]⟩,⟨.or,[34,6]⟩,⟨.and,[13,35]⟩,⟨.or,[21,24]⟩,⟨.or,[37,27]⟩,⟨.or,[38,30]⟩,⟨.or,[39,33]⟩,⟨.or,[40,36]⟩],41⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem high01Correct : correct 0 1 high01 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : high01.eval (List.ofFn x ++ [x 0 || x 1]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = ((((((((x 7 && ((x 0 || x 1) || x 3)) || x 8) && ((x 7 && ((x 0 || x 1) || x 3)) || ((x 1 || x 2) || x 4))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 0 || x 2) || x 6))) := by
      change (Circuit.eval high01 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 0 || x 1]) = _
      simp [high01,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      try simp only [rescue]
      simp only [Bool.or_false, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem high01Tests : high01.size = 27 ∧ nice high01 ∧ chosenPair 0 1 = true ∧
    ∀ t : Bool, marked 0 1 high01 t = false := by decide +kernel

def low02 : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[15,3]⟩,⟨.and,[7,16]⟩,⟨.or,[1,2]⟩,⟨.or,[18,4]⟩,⟨.and,[8,19]⟩,⟨.or,[2,3]⟩,⟨.or,[21,5]⟩,⟨.and,[9,22]⟩,⟨.or,[3,4]⟩,⟨.or,[24,6]⟩,⟨.and,[10,25]⟩,⟨.or,[0,4]⟩,⟨.or,[27,5]⟩,⟨.and,[11,28]⟩,⟨.or,[1,5]⟩,⟨.or,[30,6]⟩,⟨.and,[12,31]⟩,⟨.or,[14,6]⟩,⟨.and,[13,33]⟩,⟨.or,[17,20]⟩,⟨.or,[35,23]⟩,⟨.or,[36,26]⟩,⟨.or,[37,29]⟩,⟨.or,[38,32]⟩,⟨.or,[39,34]⟩],40⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem low02Correct : correct 0 2 low02 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : low02.eval (List.ofFn x ++ [x 0 || x 2]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = (((((((x 7 && ((x 0 || x 1) || x 3)) || (x 8 && ((x 1 || x 2) || x 4))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 0 || x 2) || x 6))) := by
      change (Circuit.eval low02 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 0 || x 2]) = _
      simp [low02,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      simp only [Bool.or_false, rescue, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem low02Tests : low02.size = 26 ∧ nice low02 ∧ chosenPair 0 2 = true ∧
    ∀ t : Bool, marked 0 2 low02 t = true := by decide +kernel

def high02 : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[15,3]⟩,⟨.and,[7,16]⟩,⟨.or,[1,2]⟩,⟨.or,[18,4]⟩,⟨.or,[17,8]⟩,⟨.or,[17,19]⟩,⟨.and,[20,21]⟩,⟨.or,[2,3]⟩,⟨.or,[23,5]⟩,⟨.and,[9,24]⟩,⟨.or,[3,4]⟩,⟨.or,[26,6]⟩,⟨.and,[10,27]⟩,⟨.or,[0,4]⟩,⟨.or,[29,5]⟩,⟨.and,[11,30]⟩,⟨.or,[1,5]⟩,⟨.or,[32,6]⟩,⟨.and,[12,33]⟩,⟨.or,[14,6]⟩,⟨.and,[13,35]⟩,⟨.or,[22,25]⟩,⟨.or,[37,28]⟩,⟨.or,[38,31]⟩,⟨.or,[39,34]⟩,⟨.or,[40,36]⟩],41⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem high02Correct : correct 0 2 high02 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : high02.eval (List.ofFn x ++ [x 0 || x 2]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = ((((((((x 7 && ((x 0 || x 1) || x 3)) || x 8) && ((x 7 && ((x 0 || x 1) || x 3)) || ((x 1 || x 2) || x 4))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 0 || x 2) || x 6))) := by
      change (Circuit.eval high02 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 0 || x 2]) = _
      simp [high02,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      try simp only [rescue]
      simp only [Bool.or_false, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem high02Tests : high02.size = 27 ∧ nice high02 ∧ chosenPair 0 2 = true ∧
    ∀ t : Bool, marked 0 2 high02 t = false := by decide +kernel

def low12 : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[15,3]⟩,⟨.and,[7,16]⟩,⟨.or,[14,4]⟩,⟨.and,[8,18]⟩,⟨.or,[2,3]⟩,⟨.or,[20,5]⟩,⟨.and,[9,21]⟩,⟨.or,[3,4]⟩,⟨.or,[23,6]⟩,⟨.and,[10,24]⟩,⟨.or,[0,4]⟩,⟨.or,[26,5]⟩,⟨.and,[11,27]⟩,⟨.or,[1,5]⟩,⟨.or,[29,6]⟩,⟨.and,[12,30]⟩,⟨.or,[0,2]⟩,⟨.or,[32,6]⟩,⟨.and,[13,33]⟩,⟨.or,[17,19]⟩,⟨.or,[35,22]⟩,⟨.or,[36,25]⟩,⟨.or,[37,28]⟩,⟨.or,[38,31]⟩,⟨.or,[39,34]⟩],40⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem low12Correct : correct 1 2 low12 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : low12.eval (List.ofFn x ++ [x 1 || x 2]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = (((((((x 7 && ((x 0 || x 1) || x 3)) || (x 8 && ((x 1 || x 2) || x 4))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 0 || x 2) || x 6))) := by
      change (Circuit.eval low12 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 1 || x 2]) = _
      simp [low12,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      simp only [Bool.or_false, rescue, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem low12Tests : low12.size = 26 ∧ nice low12 ∧ chosenPair 1 2 = true ∧
    ∀ t : Bool, marked 1 2 low12 t = true := by decide +kernel

def high12 : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[15,3]⟩,⟨.and,[7,16]⟩,⟨.or,[14,4]⟩,⟨.or,[17,8]⟩,⟨.or,[17,18]⟩,⟨.and,[19,20]⟩,⟨.or,[2,3]⟩,⟨.or,[22,5]⟩,⟨.and,[9,23]⟩,⟨.or,[3,4]⟩,⟨.or,[25,6]⟩,⟨.and,[10,26]⟩,⟨.or,[0,4]⟩,⟨.or,[28,5]⟩,⟨.and,[11,29]⟩,⟨.or,[1,5]⟩,⟨.or,[31,6]⟩,⟨.and,[12,32]⟩,⟨.or,[0,2]⟩,⟨.or,[34,6]⟩,⟨.and,[13,35]⟩,⟨.or,[21,24]⟩,⟨.or,[37,27]⟩,⟨.or,[38,30]⟩,⟨.or,[39,33]⟩,⟨.or,[40,36]⟩],41⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem high12Correct : correct 1 2 high12 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : high12.eval (List.ofFn x ++ [x 1 || x 2]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = ((((((((x 7 && ((x 0 || x 1) || x 3)) || x 8) && ((x 7 && ((x 0 || x 1) || x 3)) || ((x 1 || x 2) || x 4))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 0 || x 2) || x 6))) := by
      change (Circuit.eval high12 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 1 || x 2]) = _
      simp [high12,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      try simp only [rescue]
      simp only [Bool.or_false, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem high12Tests : high12.size = 27 ∧ nice high12 ∧ chosenPair 1 2 = true ∧
    ∀ t : Bool, marked 1 2 high12 t = false := by decide +kernel

def low13 : Circuit := ⟨[⟨.or,[14,0]⟩,⟨.and,[7,15]⟩,⟨.or,[1,2]⟩,⟨.or,[17,4]⟩,⟨.and,[8,18]⟩,⟨.or,[2,3]⟩,⟨.or,[20,5]⟩,⟨.and,[9,21]⟩,⟨.or,[3,4]⟩,⟨.or,[23,6]⟩,⟨.and,[10,24]⟩,⟨.or,[0,4]⟩,⟨.or,[26,5]⟩,⟨.and,[11,27]⟩,⟨.or,[1,5]⟩,⟨.or,[29,6]⟩,⟨.and,[12,30]⟩,⟨.or,[0,2]⟩,⟨.or,[32,6]⟩,⟨.and,[13,33]⟩,⟨.or,[16,19]⟩,⟨.or,[35,22]⟩,⟨.or,[36,25]⟩,⟨.or,[37,28]⟩,⟨.or,[38,31]⟩,⟨.or,[39,34]⟩],40⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem low13Correct : correct 1 3 low13 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : low13.eval (List.ofFn x ++ [x 1 || x 3]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = (((((((x 7 && ((x 1 || x 3) || x 0)) || (x 8 && ((x 1 || x 2) || x 4))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 0 || x 2) || x 6))) := by
      change (Circuit.eval low13 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 1 || x 3]) = _
      simp [low13,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      simp only [Bool.or_false, rescue, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem low13Tests : low13.size = 26 ∧ nice low13 ∧ chosenPair 1 3 = true ∧
    ∀ t : Bool, marked 1 3 low13 t = true := by decide +kernel

def high13 : Circuit := ⟨[⟨.or,[14,0]⟩,⟨.and,[7,15]⟩,⟨.or,[1,2]⟩,⟨.or,[17,4]⟩,⟨.or,[16,8]⟩,⟨.or,[16,18]⟩,⟨.and,[19,20]⟩,⟨.or,[2,3]⟩,⟨.or,[22,5]⟩,⟨.and,[9,23]⟩,⟨.or,[3,4]⟩,⟨.or,[25,6]⟩,⟨.and,[10,26]⟩,⟨.or,[0,4]⟩,⟨.or,[28,5]⟩,⟨.and,[11,29]⟩,⟨.or,[1,5]⟩,⟨.or,[31,6]⟩,⟨.and,[12,32]⟩,⟨.or,[0,2]⟩,⟨.or,[34,6]⟩,⟨.and,[13,35]⟩,⟨.or,[21,24]⟩,⟨.or,[37,27]⟩,⟨.or,[38,30]⟩,⟨.or,[39,33]⟩,⟨.or,[40,36]⟩],41⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem high13Correct : correct 1 3 high13 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : high13.eval (List.ofFn x ++ [x 1 || x 3]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = ((((((((x 7 && ((x 1 || x 3) || x 0)) || x 8) && ((x 7 && ((x 1 || x 3) || x 0)) || ((x 1 || x 2) || x 4))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 0 || x 2) || x 6))) := by
      change (Circuit.eval high13 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 1 || x 3]) = _
      simp [high13,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      try simp only [rescue]
      simp only [Bool.or_false, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem high13Tests : high13.size = 27 ∧ nice high13 ∧ chosenPair 1 3 = true ∧
    ∀ t : Bool, marked 1 3 high13 t = false := by decide +kernel

def low24 : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[15,3]⟩,⟨.and,[7,16]⟩,⟨.or,[14,1]⟩,⟨.and,[8,18]⟩,⟨.or,[2,3]⟩,⟨.or,[20,5]⟩,⟨.and,[9,21]⟩,⟨.or,[3,4]⟩,⟨.or,[23,6]⟩,⟨.and,[10,24]⟩,⟨.or,[0,4]⟩,⟨.or,[26,5]⟩,⟨.and,[11,27]⟩,⟨.or,[1,5]⟩,⟨.or,[29,6]⟩,⟨.and,[12,30]⟩,⟨.or,[0,2]⟩,⟨.or,[32,6]⟩,⟨.and,[13,33]⟩,⟨.or,[17,19]⟩,⟨.or,[35,22]⟩,⟨.or,[36,25]⟩,⟨.or,[37,28]⟩,⟨.or,[38,31]⟩,⟨.or,[39,34]⟩],40⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem low24Correct : correct 2 4 low24 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : low24.eval (List.ofFn x ++ [x 2 || x 4]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = (((((((x 7 && ((x 0 || x 1) || x 3)) || (x 8 && ((x 2 || x 4) || x 1))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 0 || x 2) || x 6))) := by
      change (Circuit.eval low24 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 2 || x 4]) = _
      simp [low24,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      simp only [Bool.or_false, rescue, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem low24Tests : low24.size = 26 ∧ nice low24 ∧ chosenPair 2 4 = true ∧
    ∀ t : Bool, marked 2 4 low24 t = true := by decide +kernel

def high24 : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[15,3]⟩,⟨.and,[7,16]⟩,⟨.or,[14,1]⟩,⟨.or,[17,8]⟩,⟨.or,[17,18]⟩,⟨.and,[19,20]⟩,⟨.or,[2,3]⟩,⟨.or,[22,5]⟩,⟨.and,[9,23]⟩,⟨.or,[3,4]⟩,⟨.or,[25,6]⟩,⟨.and,[10,26]⟩,⟨.or,[0,4]⟩,⟨.or,[28,5]⟩,⟨.and,[11,29]⟩,⟨.or,[1,5]⟩,⟨.or,[31,6]⟩,⟨.and,[12,32]⟩,⟨.or,[0,2]⟩,⟨.or,[34,6]⟩,⟨.and,[13,35]⟩,⟨.or,[21,24]⟩,⟨.or,[37,27]⟩,⟨.or,[38,30]⟩,⟨.or,[39,33]⟩,⟨.or,[40,36]⟩],41⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem high24Correct : correct 2 4 high24 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : high24.eval (List.ofFn x ++ [x 2 || x 4]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = ((((((((x 7 && ((x 0 || x 1) || x 3)) || x 8) && ((x 7 && ((x 0 || x 1) || x 3)) || ((x 2 || x 4) || x 1))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 0 || x 2) || x 6))) := by
      change (Circuit.eval high24 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 2 || x 4]) = _
      simp [high24,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      try simp only [rescue]
      simp only [Bool.or_false, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem high24Tests : high24.size = 27 ∧ nice high24 ∧ chosenPair 2 4 = true ∧
    ∀ t : Bool, marked 2 4 high24 t = false := by decide +kernel

def low26 : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[15,3]⟩,⟨.and,[7,16]⟩,⟨.or,[1,2]⟩,⟨.or,[18,4]⟩,⟨.and,[8,19]⟩,⟨.or,[2,3]⟩,⟨.or,[21,5]⟩,⟨.and,[9,22]⟩,⟨.or,[3,4]⟩,⟨.or,[24,6]⟩,⟨.and,[10,25]⟩,⟨.or,[0,4]⟩,⟨.or,[27,5]⟩,⟨.and,[11,28]⟩,⟨.or,[1,5]⟩,⟨.or,[30,6]⟩,⟨.and,[12,31]⟩,⟨.or,[14,0]⟩,⟨.and,[13,33]⟩,⟨.or,[17,20]⟩,⟨.or,[35,23]⟩,⟨.or,[36,26]⟩,⟨.or,[37,29]⟩,⟨.or,[38,32]⟩,⟨.or,[39,34]⟩],40⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem low26Correct : correct 2 6 low26 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : low26.eval (List.ofFn x ++ [x 2 || x 6]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = (((((((x 7 && ((x 0 || x 1) || x 3)) || (x 8 && ((x 1 || x 2) || x 4))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 2 || x 6) || x 0))) := by
      change (Circuit.eval low26 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 2 || x 6]) = _
      simp [low26,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      simp only [Bool.or_false, rescue, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem low26Tests : low26.size = 26 ∧ nice low26 ∧ chosenPair 2 6 = true ∧
    ∀ t : Bool, marked 2 6 low26 t = true := by decide +kernel

def high26 : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[15,3]⟩,⟨.and,[7,16]⟩,⟨.or,[1,2]⟩,⟨.or,[18,4]⟩,⟨.or,[17,8]⟩,⟨.or,[17,19]⟩,⟨.and,[20,21]⟩,⟨.or,[2,3]⟩,⟨.or,[23,5]⟩,⟨.and,[9,24]⟩,⟨.or,[3,4]⟩,⟨.or,[26,6]⟩,⟨.and,[10,27]⟩,⟨.or,[0,4]⟩,⟨.or,[29,5]⟩,⟨.and,[11,30]⟩,⟨.or,[1,5]⟩,⟨.or,[32,6]⟩,⟨.and,[12,33]⟩,⟨.or,[14,0]⟩,⟨.and,[13,35]⟩,⟨.or,[22,25]⟩,⟨.or,[37,28]⟩,⟨.or,[38,31]⟩,⟨.or,[39,34]⟩,⟨.or,[40,36]⟩],41⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem high26Correct : correct 2 6 high26 := by
  intro x
  rw [← edgeCorrect x]
  suffices h : high26.eval (List.ofFn x ++ [x 2 || x 6]) =
      edgeList.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) by rw [h]
  calc
    _ = ((((((((x 7 && ((x 0 || x 1) || x 3)) || x 8) && ((x 7 && ((x 0 || x 1) || x 3)) || ((x 1 || x 2) || x 4))) || (x 9 && ((x 2 || x 3) || x 5))) || (x 10 && ((x 3 || x 4) || x 6))) || (x 11 && ((x 0 || x 4) || x 5))) || (x 12 && ((x 1 || x 5) || x 6))) || (x 13 && ((x 2 || x 6) || x 0))) := by
      change (Circuit.eval high26 [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 2 || x 6]) = _
      simp [high26,Circuit.eval,Circuit.wires,GateOp.eval]
    _ = _ := by
      change _ = ((x 0 && x 7) || ((x 1 && x 7) || ((x 3 && x 7) || ((x 1 && x 8) || ((x 2 && x 8) || ((x 4 && x 8) || ((x 2 && x 9) || ((x 3 && x 9) || ((x 5 && x 9) || ((x 3 && x 10) || ((x 4 && x 10) || ((x 6 && x 10) || ((x 0 && x 11) || ((x 4 && x 11) || ((x 5 && x 11) || ((x 1 && x 12) || ((x 5 && x 12) || ((x 6 && x 12) || ((x 0 && x 13) || ((x 2 && x 13) || ((x 6 && x 13) || false)))))))))))))))))))))
      try simp only [rescue]
      simp only [Bool.or_false, rightOr, leftOr]
      ac_rfl
set_option maxRecDepth 65536 in
theorem high26Tests : high26.size = 27 ∧ nice high26 ∧ chosenPair 2 6 = true ∧
    ∀ t : Bool, marked 2 6 high26 t = false := by decide +kernel
end PEqualNP.Outside.L_meta_17233
