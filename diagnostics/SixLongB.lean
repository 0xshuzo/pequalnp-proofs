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

end PEqualNP.Outside.L_meta_10007.Torus
