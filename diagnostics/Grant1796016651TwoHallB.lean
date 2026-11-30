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
  have cp : 0 < P.card := by dsimp only [P]; have := Finset.pred_card_le_card_erase (a := e) (s := F a); omega
  have cq : 0 < Q.card := by dsimp only [Q]; have := Finset.pred_card_le_card_erase (a := e) (s := F b); omega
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
  have alt (j : ↥({a,b} : Finset Nat)) : j.val = a ∨ j.val = b := by
    exact Finset.mem_insert.mp j.property |>.imp_right Finset.mem_singleton.mp
  refine ⟨⟨f,?_⟩,?_⟩
  · intro i j eq
    apply Subtype.ext
    rcases alt i with h|h <;> rcases alt j with k|k
    · exact h.trans k.symm
    · exact (xy (by simpa only [f, h, k, if_true, if_false, ab.symm, ↓reduceIte] using eq)).elim
    · exact (xy (by simpa only [f, h, k, if_true, if_false, ab.symm, ↓reduceIte] using eq.symm)).elim
    · exact h.trans k.symm
  · intro i
    rcases alt i with h|h
    · simpa only [f,h,if_true,↓reduceIte] using (show x ∈ (F a).erase e from hx)
    · simpa only [f,h,ab.symm,if_false,↓reduceIte] using (show y ∈ (F b).erase e from hy)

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

theorem two_saturated {α : Type} [DecidableEq α] (S U : Finset α) (I J : Finset Nat)
    (two : J.card = 2) (su : S ⊆ U) (ij : I ⊆ J)
    (balance : S.card + J.card = U.card + I.card)
    {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) (ab : a ≠ b) : I = J ∧ S = U := by
  classical
  have sub : {a,b} ⊆ I := by simpa [Finset.insert_subset_iff] using And.intro ha hb
  have lo : 2 ≤ I.card := by simpa [Finset.card_pair ab] using Finset.card_le_card sub
  have eq := Finset.eq_of_subset_of_card_le ij (by omega)
  exact ⟨eq, Finset.eq_of_subset_of_card_le su (by omega)⟩

end PEqualNP.Outside.L_meta_17647
