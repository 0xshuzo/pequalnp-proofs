import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9743_aux.PairSurplus
open Finset
variable {V : Type} [DecidableEq V]
abbrev Bank (V : Type) := Finset (Finset V)
def Recipe (D : Bank V) (q : Finset V) := ∃ a b : Finset V,
  a ≠ q ∧ b ≠ q ∧ (2 ≤ a.card → a∈D) ∧ (2 ≤ b.card → b∈D) ∧
  (q=a∪b ∨ q=a∩b)

theorem privateUnder {D Q : Bank V} {q : Finset V} (mem : q∈Q) (big : 3≤q.card)
    (thin : ∀ x∈Q,∀ y∈Q,x≠y → (x∩y).card≤1)
    (one : (D \ Q).card≤1) (gener : Recipe D q) :
    ∃ a∈D \ Q,2≤a.card ∧ a⊆q := by
  classical
  obtain ⟨a,b,na,nb,pa,pb,h|h⟩ := gener
  · have work {r : Finset V} (ne : r≠q) (small : r⊆q) (br : 2≤r.card) (here : r∈D) :
        ∃ v∈D \ Q,2≤v.card ∧ v⊆q := by
      have off : r∉Q := by
        intro inQ
        have z := thin r inQ q mem ne
        rw [Finset.inter_eq_left.mpr small] at z
        omega
      exact ⟨r,Finset.mem_sdiff.mpr ⟨here,off⟩,br,small⟩
    have sa : a⊆q := h ▸ Finset.subset_union_left
    have sb : b⊆q := h ▸ Finset.subset_union_right
    have bound := Finset.card_union_le a b
    rw [←h] at bound
    by_cases ba : 2≤a.card
    · exact work na sa ba (pa ba)
    · have bb : 2≤b.card := by omega
      exact work nb sb bb (pb bb)
  · have work {r : Finset V} (ne : r≠q) (small : q⊆r) (p : 2≤r.card → r∈D) : r∈D \ Q := by
      have size := Finset.card_le_card small
      refine Finset.mem_sdiff.mpr ⟨p (by omega),?_⟩
      intro inQ
      have z := thin q mem r inQ (Ne.symm ne)
      rw [Finset.inter_eq_left.mpr small] at z
      omega
    have sa : q⊆a := h ▸ Finset.inter_subset_left
    have sb : q⊆b := h ▸ Finset.inter_subset_right
    have eq := Finset.card_le_one.mp one a (work na sa pa) b (work nb sb pb)
    subst b
    exact False.elim (na (by simpa using h.symm))

theorem twoExtra {D Q : Bank V} (incl : Q⊆D) (thin : ∀ x∈Q,∀ y∈Q,x≠y → (x∩y).card≤1)
    (construct : ∀q∈Q,Recipe D q) {x y : Finset V} (hx : x∈Q) (hy : y∈Q)
    (ne : x≠y) (bx : 3≤x.card) (byy : 3≤y.card) : Q.card+2 ≤ D.card := by
  classical
  by_contra! bad
  have one : (D \ Q).card≤1 := by
    have z := Finset.card_sdiff_of_subset incl
    have z2 := Finset.card_le_card incl
    omega
  obtain ⟨a,ha,ab,ax⟩ := privateUnder hx bx thin one (construct _ hx)
  obtain ⟨b,hb,_,by'⟩ := privateUnder hy byy thin one (construct _ hy)
  have eq := Finset.card_le_one.mp one a ha b hb
  subst b
  have sub : a⊆x∩y := Finset.subset_inter ax by'
  have small := Finset.card_le_card sub
  have limit := thin x hx y hy ne
  omega
end PEqualNP.Outside.L_meta_9743_aux.PairSurplus
