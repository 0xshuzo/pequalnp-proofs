import Mathlib
import PEqualNP.Defs
namespace Pencil17162
open Finset
variable {V : Type*} [DecidableEq V]
lemma pieces (S U : Finset V) : (S\U).card+(S∩U).card=S.card := by
  have eq : S\U=S\(S∩U) := by ext; simp; tauto
  rw [eq,card_sdiff_add_card_eq_card inter_subset_left]

theorem nine (U R : Finset V) (b : Nat) (size : R.card=13) (near : 12≤(R∩U).card)
    (chart : ∀ v∈R,∃ T Y : Finset V, v∈T ∧ T.card=4 ∧ Y.card=9 ∧ Disjoint R Y ∧
      (Y\U).card+U.card≤(T∩U).card+b) : 18≤b := by
  classical
  have feasible (v : V) (vr : v∈R) :
      ∃ T : Finset V, v∈T ∧ T.card=4 ∧ 9+(R∩U).card ≤ (T∩U).card+b := by
    obtain ⟨T,Y,vt,ts,ys,dis,lim⟩ := chart v vr
    have sub : (R∩U)∪(Y∩U)⊆U := union_subset inter_subset_right inter_subset_right
    have le := card_le_card sub
    rw [card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)] at le
    have spl := pieces Y U
    exact ⟨T,vt,ts,by omega⟩
  by_cases all : R⊆U
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0<R.card by omega)
    obtain ⟨T,vt,ts,limit⟩ := feasible v hv
    rw [inter_eq_left.mpr all,size] at limit
    have le := card_le_card (inter_subset_left : T∩U⊆T)
    omega
  · obtain ⟨v,vr,vu⟩ := Finset.not_subset.mp all
    obtain ⟨T,vt,ts,limit⟩ := feasible v vr
    have sub : T∩U ⊆ T.erase v := by
      intro t ht
      obtain ⟨tt,tu⟩ := mem_inter.mp ht
      exact mem_erase.mpr ⟨fun eq => vu (eq ▸ tu),tt⟩
    have le := card_le_card sub
    rw [card_erase_of_mem vt,ts] at le
    omega

theorem expansion (A B : Finset V) (neighbors : V → Finset V)
    (inc : ∀x∈A,neighbors x⊆B)
    (two : ∀x∈A,∀y∈A,x≠y → 7≤(neighbors x ∪ neighbors y).card)
    (three : ∀x∈A,∀y∈A,∀z∈A,x≠y → x≠z → y≠z →
      9≤(neighbors x ∪ neighbors y ∪ neighbors z).card) :
    (2≤A.card → 7≤B.card) ∧ (3≤A.card → 9≤B.card) := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
    exact (two x hx y hy ne).trans (card_le_card (union_subset (inc x hx) (inc y hy)))
  · intro h
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp h
    exact (three x hx y hy z hz xy xz yz).trans (card_le_card (union_subset (union_subset (inc x hx) (inc y hy)) (inc z hz)))

theorem dichotomy (r c : Nat) (r7 : 2≤13-r → 7≤c) (c7 : 2≤13-c → 7≤r)
    (r9 : 3≤13-r → 9≤c) (c9 : 3≤13-c → 9≤r) : 12≤r ∨ 12≤c ∨ 18≤r+c := by omega
end Pencil17162
