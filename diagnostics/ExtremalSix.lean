import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10007.Torus
open Finset
abbrev V := Fin 31
abbrev Box := Finset V × Finset V
def row (i : V) : Nat := ![1141899472,136315297,272630594,545261188,1090522376,33561105,67122210,134244420,268488840,536977680,1073955360,427073,854146,1708292,3416584,6833168,13666336,27332672,54665344,109330688,218661376,437322752,874645504,1749291008,1351098369,554713091,1109426182,71368717,142737434,285474868,570949736] i
def inc (p l : V) := (row p).testBit l.val
def r8 (i : V) : V := ![0,4,9,23,13,22,17,28,26,19,25,5,10,1,3,6,18,15,24,2,30,8,11,14,16,12,21,7,27,20,29] i
def c8 (i : V) : V := ![11,16,27,2,26,24,4,30,8,29,12,17,21,23,1,25,14,0,9,5,7,10,13,22,19,28,6,3,15,18,20] i
def r12 (i : V) : V := ![0,1,2,8,4,29,27,17,3,9,24,30,18,13,21,28,25,7,12,19,22,14,20,26,10,16,23,6,15,5,11] i
def c12 (i : V) : V := ![5,22,12,10,4,0,6,7,8,28,3,24,2,16,23,29,13,19,25,17,20,27,1,14,11,18,26,21,9,15,30] i
def pt (i : Fin 6) : V := ![3,23,14,28,27,7] i
def ln (i : Fin 6) : V := ![3,2,27,22,13,23] i
def Holds (b : Box) (p l : V) := p ∈ b.1 ∧ l ∈ b.2
def Legal (b : Box) := ∀ p ∈ b.1, ∀ l ∈ b.2, inc p l = false
def stable (rp cp : V → V) (b : Box) :=
  (∀ p ∈ b.1, rp p ∈ b.1) ∧ (∀ l ∈ b.2, cp l ∈ b.2)
def Short (b : Box) := stable r12 c12 b ∨ stable r8 c8 b
noncomputable instance (b : Box) : Decidable (¬ Short b) := Classical.propDecidable _

theorem cells : ∀ i, inc (pt i) (ln i) = false := by decide +kernel
theorem distinctCuts : ∀ i j, i ≠ j →
    inc (pt i) (ln j) = true ∨ inc (pt j) (ln i) = true := by decide +kernel
abbrev bad (p l u v : V) := inc p v = true ∨ inc u l = true
theorem fail12 : ∀ i, bad (pt i) (ln i) (r12 (pt i)) (c12 (ln i)) := by decide +kernel
theorem fail8 : ∀ i, bad (pt i) (ln i) (r8 (pt i)) (c8 (ln i)) ∨
    bad (pt i) (ln i) (r8 (r8 (pt i))) (c8 (c8 (ln i))) := by decide +kernel

theorem compatible {b p l u v} (ok : Legal b) (a : Holds b p l) (b' : Holds b u v) :
    ¬ bad p l u v := by
  rintro (e|e)
  · have h := ok p a.1 v b'.2
    simp [e] at h
  · have h := ok u b'.1 l a.2
    simp [e] at h

theorem moved {rp cp b p l} (s : stable rp cp b) (h : Holds b p l) :
    Holds b (rp p) (cp l) := ⟨s.1 _ h.1,s.2 _ h.2⟩

theorem longBox {b} (ok : Legal b) (i : Fin 6) (hit : Holds b (pt i) (ln i)) : ¬Short b := by
  rintro (s|s)
  · exact compatible ok hit (moved s hit) (fail12 i)
  · rcases fail8 i with one|two
    · exact compatible ok hit (moved s hit) one
    · exact compatible ok hit (moved s (moved s hit)) two

/-- This restriction applies to every physical cover of the 31 by 31 board. -/
theorem sixLong (B : List Box) (legal : ∀ b ∈ B, Legal b)
    (cover : ∀ p l, inc p l = false → ∃ b ∈ B, Holds b p l) :
    6 ≤ (B.toFinset.filter fun b => ¬Short b).card := by
  classical
  choose pick mem hits using fun i => cover (pt i) (ln i) (cells i)
  have inj : Function.Injective pick := by
    intro i j eq
    by_contra ne
    have hj := hits j
    rw [←eq] at hj
    exact compatible (legal _ (mem i)) (hits i) hj (distinctCuts i j ne)
  have sub : Finset.univ.image pick ⊆ B.toFinset.filter (fun b => ¬Short b) := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem i),longBox (legal _ (mem i)) i (hits i)⟩
  have num := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at num
  simpa only [Finset.card_univ,Fintype.card_fin] using num

def px : Fin 8 → Fin 6 → V := ![![3,23,14,28,27,7],![28,27,7,10,25,12],![10,25,12,20,30,29],![20,30,29,21,8,26],![21,8,26,17,15,6],![17,15,6,18,24,16],![18,24,16,5,22,11],![5,22,11,23,14,3]]
def lx : Fin 8 → Fin 6 → V := ![![3,2,27,22,13,23],![14,1,16,0,11,17],![19,5,24,29,18,9],![28,15,25,3,2,27],![21,10,12,14,1,16],![13,23,22,19,5,24],![11,17,0,28,15,25],![18,9,29,21,10,12]]

theorem rotatedCuts (k : Fin 8) : ∀ i j, i ≠ j → bad (px k i) (lx k i) (px k j) (lx k j) := by
  fin_cases k <;> decide +kernel
instance (b : Box) (x y : V) : Decidable (Holds b x y) := by unfold Holds; infer_instance
abbrev I := Fin 8 × Fin 6
abbrev flag (t : I) : V × V := (px t.1 t.2,lx t.1 t.2)
theorem cleanFlags (k : Fin 8) : ∀ j, inc (px k j) (lx k j) = false := by
  fin_cases k <;> decide +kernel
set_option maxHeartbeats 1600000 in
theorem uniqueFlags (i j : I) (eq : flag i = flag j) : i = j := by
  have allPairs (a b : Fin 8) : ∀ u v : Fin 6, (px a u, lx a u) = (px b v, lx b v) → (a,u) = (b,v) := by
    fin_cases a <;> fin_cases b <;> decide +kernel
  exact allPairs i.1 j.1 i.2 j.2 eq

theorem atMostEight (b : Box) (leg : Legal b) :
    Fintype.card {t : I // Holds b (px t.1 t.2) (lx t.1 t.2)} ≤ 8 := by
  let color (v : {t : I // Holds b (px t.1 t.2) (lx t.1 t.2)}) : Fin 8 := v.1.1
  have inj : Function.Injective color := by
    rintro ⟨⟨a,i⟩,hi⟩ ⟨⟨c,j⟩,hj⟩ same
    change a = c at same
    subst c
    have e : i = j := by
      by_contra ne
      exact compatible leg hi hj (rotatedCuts a i j ne)
    subst j
    rfl
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective color inj
def grip : Fin 6 → Nat × Nat := ![(2360328,2627593),(58720512,2231332),(67194880,151131137),(269615136,809787392),(1212186624,8692226),(536873152,583074304)]
def encloses (b : Nat × Nat) (p l : V) := b.1.testBit p.val && b.2.testBit l.val
theorem sixControl (k : Fin 8) : ∀ j, ∃ h, encloses (grip h) (px k j) (lx k j) = true := by
  fin_cases k <;> decide +kernel
set_option maxHeartbeats 1600000 in
theorem gripsLegal (h : Fin 6) : ∀ p l : V, encloses (grip h) p l = true → inc p l = false := by
  fin_cases h <;> decide +kernel

theorem badHalf (k : Fin 8) : ∀ j,
    bad (px k j) (lx k j) (r12 (px k j)) (c12 (lx k j)) := by
  fin_cases k <;> decide +kernel
theorem badThird (k : Fin 8) : ∀ j,
    bad (px k j) (lx k j) (r8 (px k j)) (c8 (lx k j)) ∨
    bad (px k j) (lx k j) (r8 (r8 (px k j))) (c8 (c8 (lx k j))) := by
  fin_cases k <;> decide +kernel
theorem mustMove (k : Fin 8) (j : Fin 6) {b : Box} (law : Legal b)
    (here : Holds b (px k j) (lx k j)) : ¬Short b := by
  rintro (s|s)
  · exact compatible law here (moved s here) (badHalf k j)
  · rcases badThird k j with h|h
    · exact compatible law here (moved s here) h
    · exact compatible law here (moved s (moved s here)) h

/-- Six unrestricted slots against any bank of short slots must each hit exactly one
    protected flag in every row of the eight-clique partition. -/
theorem oneOfEach (unrestricted : Fin 6 → Box) (other : List Box)
    (valid : ∀ i, Legal (unrestricted i))
    (tailLaw : ∀ b ∈ other, Legal b ∧ Short b)
    (cover : ∀ p l, inc p l = false →
      (∃ i, Holds (unrestricted i) p l) ∨ ∃ b ∈ other, Holds b p l)
    (k : Fin 8) (i : Fin 6) : ∃! j, Holds (unrestricted i) (px k j) (lx k j) := by
  have useFirst (j : Fin 6) : ∃ u, Holds (unrestricted u) (px k j) (lx k j) := by
    rcases cover _ _ (cleanFlags k j) with done'|⟨b,m,h⟩
    · exact done'
    · exact False.elim (mustMove k j (tailLaw b m).1 h (tailLaw b m).2)
  choose f hf using useFirst
  have inj : Function.Injective f := by
    intro x y eq
    by_contra different
    have h := hf y
    rw [←eq] at h
    exact compatible (valid _) (hf x) h (rotatedCuts k x y different)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj i
  refine ⟨j, hj ▸ hf j, ?_⟩
  intro y hy
  by_contra different
  have h : Holds (unrestricted i) (px k j) (lx k j) := hj ▸ hf j
  exact compatible (valid _) hy h (rotatedCuts k y j different)
end PEqualNP.Outside.L_meta_10007.Torus
