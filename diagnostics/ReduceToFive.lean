import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9806.CoreEmbedding
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
abbrev Atom := Fin 23
abbrev Code := Fin 32
def bitsLe (a b : Nat) := (a &&& b) == a
def bits (i : Atom) : Nat := (![0,11,22,24,27,30,31,34,43,44,46,47,49,51,54,55,57,58,59,60,61,62,63] : Fin 23 → Nat) i
def fixed : Fin 4 → Atom := ![3,7,18,21]
def target : Fin 4 → Code := ![1,2,27,23]
def consistent (i j : Atom) (a b : Code) : Prop :=
  (i = j → a = b) ∧ (i ≠ j → a ≠ b) ∧
  (bitsLe (bits i) (bits j) = true → bitsLe a.val b.val = true) ∧
  (bitsLe (bits j) (bits i) = true → bitsLe b.val a.val = true)
instance (i j : Atom) (a b : Code) : Decidable (consistent i j a b) := by
  unfold consistent
  infer_instance
def graph (x : Fin 14 → Bool) := (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def pins (l r : Nat) : Fin 14 → Bool := ![l.testBit 0,l.testBit 1,l.testBit 2,l.testBit 3,l.testBit 4,l.testBit 5,l.testBit 6,r.testBit 0,r.testBit 1,r.testBit 2,r.testBit 3,r.testBit 4,r.testBit 5,r.testBit 6]
def board (l r : Nat) := graph (pins l r)

abbrev Six := Fin 64
def rawSide (right : Bool) (i : Atom) : Nat :=
  if right then ![0,64,4,2,66,6,70,1,65,32,33,97,16,17,5,21,18,3,83,34,50,39,119] i else ![1,9,65,33,41,97,105,17,25,5,21,29,3,19,81,83,35,49,59,37,39,117,127] i
def atSide (right : Bool) (a y : Nat) := if right then board y a else board a y
private theorem comparable : ∀ (s : Bool) (a b : Atom), bitsLe (bits a) (bits b) = true →
    bitsLe (rawSide s a) (rawSide s b) = true := by decide +kernel
private theorem distinctProbe : ∀ (s : Bool) (a b : Atom), a ≠ b → ∃ j : Fin 7,
    atSide s (rawSide s a) (2^j.val) ≠ atSide s (rawSide s b) (2^j.val) := by decide +kernel
private theorem leftContains : ∀ a, bitsLe 1 (rawSide false a) = true := by decide +kernel
private theorem rightBelow : ∀ a, bitsLe (rawSide true a) 119 = true := by decide +kernel
def sees (a : Six) (i : Fin 6) := a.val.testBit i.val
def shrink (i : Fin 6) (a : Six) : Code :=
  ⟨((a.val % (2^i.val)) + ((a.val / (2^(i.val+1))) * (2^i.val))) % 32, Nat.mod_lt _ (by decide)⟩
private theorem diffSlot : ∀ a b : Six, bitsLe a.val b.val = true → a ≠ b → ∃ i, sees a i = false ∧ sees b i = true := by
  decide +kernel
private theorem bitUp (i : Fin 6) : ∀ a b : Six, bitsLe a.val b.val = true → sees a i = true → sees b i = true := by
  fin_cases i <;> decide +kernel
private theorem downUp (i : Fin 6) : ∀ a b : Six, bitsLe a.val b.val = true → bitsLe (shrink i a).val (shrink i b).val = true := by
  fin_cases i <;> decide +kernel
private theorem downInj (i : Fin 6) : ∀ a b : Six, sees a i = sees b i → shrink i a = shrink i b → a = b := by
  fin_cases i <;> decide +kernel

theorem cutToFive (s : Bool) (E : Nat → Six) (D : Six → Nat → Bool)
    (mono : ∀ a b, bitsLe a b = true → bitsLe (E a).val (E b).val = true)
    (reads : ∀ a y, D (E a) y = atSide s a y) :
    ∃ F : Atom → Code, ∀ i j, consistent i j (F i) (F j) := by
  have different {a b y : Nat} (ne : atSide s a y ≠ atSide s b y) : E a ≠ E b := by
    intro e
    apply ne
    rw [←reads,←reads,e]
  have slot : ∃ t : Fin 6, ∀ i j, sees (E (rawSide s i)) t = sees (E (rawSide s j)) t := by
    cases s with
    | false =>
      have diff : E 0 ≠ E 1 := different (y:=8) (by decide)
      obtain ⟨t,_,h⟩ := diffSlot (E 0) (E 1) (mono 0 1 (by decide)) diff
      exact ⟨t,fun i j => (bitUp t _ _ (mono _ _ (leftContains i)) h).trans
        (bitUp t _ _ (mono _ _ (leftContains j)) h).symm⟩
    | true =>
      have diff : E 119 ≠ E 127 := different (y:=1) (by decide)
      obtain ⟨t,h,_⟩ := diffSlot (E 119) (E 127) (mono _ _ (by decide)) diff
      have zero (i : Atom) : sees (E (rawSide true i)) t = false := by
        cases hi : sees (E (rawSide true i)) t with
        | false => rfl
        | true =>
          have no := bitUp t _ _ (mono _ _ (rightBelow i)) hi
          rw [h] at no
          contradiction
      exact ⟨t,fun i j => (zero i).trans (zero j).symm⟩
  obtain ⟨t,ht⟩ := slot
  let F (i : Atom) := shrink t (E (rawSide s i))
  have inj : Function.Injective F := by
    intro a b eq
    by_contra neq
    obtain ⟨j,h⟩ := distinctProbe s a b neq
    exact different h (downInj t _ _ (ht a b) eq)
  have up (a b : Atom) (h : bitsLe (bits a) (bits b) = true) :
      bitsLe (F a).val (F b).val = true :=
    downUp t _ _ (mono _ _ (comparable s a b h))
  exact ⟨F,fun i j => ⟨congrArg F, fun ne eq => ne (inj eq),up i j,up j i⟩⟩

end PEqualNP.Outside.L_meta_9806.CoreEmbedding
