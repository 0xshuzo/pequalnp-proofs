import PEqualNP.Defs

namespace PairCapacity
open Finset
abbrev V := Fin 31
abbrev Cell := V × V
abbrev Box := Finset V × Finset V
def row (i : V) : Nat := ![1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736] i
def inc (p l : V) : Bool := (row p).testBit l.val
def conflict (x y : Cell) : Prop := inc x.1 y.2 = true ∨ inc y.1 x.2 = true
def blank (x : Cell) : Prop := inc x.1 x.2 = false
def holds (r : Box) (x : Cell) : Prop := x.1 ∈ r.1 ∧ x.2 ∈ r.2
def legal (r : Box) : Prop := ∀ p ∈ r.1, ∀ j ∈ r.2, inc p j = false
theorem disjointHits {r x y} (ok : legal r) (a : holds r x) (b : holds r y)
    (bad : conflict x y) : False := by
  rcases bad with h|h
  · have e := ok _ a.1 _ b.2
    simp [h] at e
  · have e := ok _ b.1 _ a.2
    simp [h] at e

noncomputable def owners {k : Nat} (R : Fin k → Box) (x : Cell) : Finset (Fin k) := by
  classical
  exact univ.filter fun i => holds (R i) x

theorem pairPrice {k n t : Nat} (R : Fin k → Box) (x y : Cell)
    (valid : ∀ i, legal (R i)) (cover : ∀ z, blank z → ∃ i, holds (R i) z)
    (cross : conflict x y) (z : Fin n → Cell)
    (safe : ∀ i, blank (z i)) (cx : ∀ i, conflict x (z i)) (cy : ∀ i, conflict y (z i))
    (price : ∀ c : Fin n → Fin t, ∃ i j, conflict (z i) (z j) ∧ c i = c j) :
    (owners R x).card + (owners R y).card + (t+1) ≤ k := by
  classical
  let A := owners R x
  let B := owners R y
  let T := (A ∪ B)ᶜ
  have memA {i} : i ∈ A ↔ holds (R i) x := by simp [A,owners]
  have memB {i} : i ∈ B ↔ holds (R i) y := by simp [B,owners]
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    disjointHits (valid _) (memA.mp ha) (memB.mp hb) cross
  have tot : T.card + (A.card + B.card) = k := by
    have h := Finset.card_compl_add_card (A ∪ B)
    simpa [T,Finset.card_union_of_disjoint dis] using h
  have ht : t < T.card := by
    by_contra! h
    choose f hf using fun i => cover (z i) (safe i)
    have hfT (i) : f i ∈ T := by
      simp only [T,Finset.mem_compl,Finset.mem_union,not_or]
      exact ⟨fun e => disjointHits (valid _) (memA.mp e) (hf i) (cx i),
             fun e => disjointHits (valid _) (memB.mp e) (hf i) (cy i)⟩
    let pick (i : Fin n) : T := ⟨_,hfT i⟩
    have small : Fintype.card T ≤ t := by simpa using h
    let enc (a : T) : Fin t := Fin.castLE small (Fintype.equivFin T a)
    have inj : Function.Injective enc := by
      intro a b eq
      apply (Fintype.equivFin T).injective
      apply Fin.ext
      exact congrArg (fun z : Fin t => z.val) eq
    obtain ⟨i,j,edge,eq⟩ := price (fun i => enc (pick i))
    have same : f i = f j := congrArg Subtype.val (inj eq)
    exact disjointHits (valid _) (hf i) (same.symm ▸ hf j) edge
  change A.card + B.card + (t+1) ≤ k
  omega

end PairCapacity
