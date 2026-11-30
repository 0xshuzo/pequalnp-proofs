import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17647

def Robust {α : Type} [DecidableEq α] (S : Finset α) (I : Finset Nat) (F : Nat → Finset α) :=
  ∀ e ∈ S, ∃ pick : ↥I ↪ α, ∀ i : I, pick i ∈ (F i).erase e

theorem robust_pair {α : Type} [DecidableEq α] (F : Nat → Finset α) (a b : Nat) (ab : a ≠ b)
    (na : 2 ≤ (F a).card) (nb : 2 ≤ (F b).card) (big : 3 ≤ (F a ∪ F b).card) :
    Robust (F a ∪ F b) {a,b} F := by
  classical
  intro e he
  let P := (F a).erase e
  let Q := (F b).erase e
  have cp : 0 < P.card := by have := Finset.pred_card_le_card_erase (a := e) (s := F a); omega
  have cq : 0 < Q.card := by have := Finset.pred_card_le_card_erase (a := e) (s := F b); omega
  have uq : P ∪ Q = (F a ∪ F b).erase e := by ext z; simp [P,Q]; tauto
  have two : 2 ≤ (P ∪ Q).card := by rw [uq,Finset.card_erase_of_mem he]; omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp cp
  obtain ⟨q,hq⟩ := Finset.card_pos.mp cq
  have chooseTwo : ∃ p ∈ P, ∃ q ∈ Q, p ≠ q := by
    by_contra! no
    have pq := no p hp q hq
    have sub : P ∪ Q ⊆ {p} := by
      intro z hz
      have eq : z = p := by
        rcases Finset.mem_union.mp hz with zp | zq
        · exact (no z zp q hq).trans pq.symm
        · exact (no p hp z zq).symm
      simpa [eq]
    have c := Finset.card_le_card sub
    simp at c
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := chooseTwo
  let f (j : ↥({a,b} : Finset Nat)) := if j.val = a then x else y
  have alt (j : ↥({a,b} : Finset Nat)) : j.val = a ∨ j.val = b := by simpa using j.property
  refine ⟨⟨f,?_⟩,?_⟩
  · intro i j eq
    apply Subtype.ext
    rcases alt i with h|h <;> rcases alt j with k|k <;> simp_all [f]
  · intro i
    rcases alt i with h|h
    · simpa [f,h] using hx
    · simpa [f,h,ab.symm] using hy

theorem robust_width {α : Type} [DecidableEq α] {S : Finset α} {I : Finset Nat} {F : Nat → Finset α}
    (h : Robust S I F) (ne : S.Nonempty) (sub : ∀ i ∈ I, F i ⊆ S) {j} (hj : j ∈ I) :
    2 ≤ (F j).card := by
  classical
  obtain ⟨e,he⟩ := ne
  obtain ⟨f,p⟩ := h e he
  let a := f ⟨j,hj⟩
  have ha : a ∈ F j := Finset.mem_of_mem_erase (p ⟨j,hj⟩)
  obtain ⟨g,q⟩ := h a (sub j hj ha)
  have hb := Finset.mem_erase.mp (q ⟨j,hj⟩)
  have pair : {g ⟨j,hj⟩,a} ⊆ F j := by simpa [Finset.insert_subset_iff] using And.intro hb.2 ha
  have c := Finset.card_le_card pair
  simpa [Finset.card_pair hb.1] using c

end PEqualNP.Outside.L_meta_17647
