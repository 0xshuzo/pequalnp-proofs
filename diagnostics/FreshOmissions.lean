import Mathlib
import PEqualNP.Defs

namespace FreshOmissions
open Finset
variable {S : Type} [DecidableEq S]
-- The relation identifies permitted AND/OR truth-vector operations, independently of gate order.
inductive Tape (I : Finset S) (op : S → S → S → Prop) : List S → Prop
  | empty : Tape I op []
  | next {w a b h} : Tape I op w → (a ∈ I ∨ a ∈ w) → (b ∈ I ∨ b ∈ w) →
      op a b h → Tape I op (h::w)

inductive Reach (I allow : Finset S) (op : S → S → S → Prop) : S → Prop
  | input {i} : i ∈ I → Reach I allow op i
  | next {a b h} : Reach I allow op a → Reach I allow op b → h ∈ allow →
      op a b h → Reach I allow op h

theorem toReach {I allow : Finset S} {op : S → S → S → Prop} {w : List S}
    (tape : Tape I op w) (sub : ∀ h ∈ w, h ∈ allow) :
    ∀ h ∈ w, Reach I allow op h := by
  induction tape with
  | empty => simp
  | @next w a b h tape ha hb opg ih =>
    have prev := ih (fun v hv => sub v (List.mem_cons_of_mem _ hv))
    intro y hy
    rcases List.mem_cons.mp hy with eq|mem
    · subst y
      exact .next (ha.elim Reach.input (prev a)) (hb.elim Reach.input (prev b))
        (sub _ (List.mem_cons_self)) opg
    · exact prev y mem

theorem first {I D : Finset S} {op : S → S → S → Prop} {w : List S}
    (tape : Tape I op w) (outside : ∃ e ∈ w, e ∉ I ∪ D) :
    ∃ h ∈ w, h ∉ I ∪ D ∧ ∃ a ∈ I ∪ D, ∃ b ∈ I ∪ D, op a b h := by
  classical
  induction tape with
  | empty => simpa using outside
  | @next w a b h tape ha hb step ih =>
    by_cases pre : ∃ e ∈ w, e ∉ I ∪ D
    · obtain ⟨z,mem,rest⟩ := ih pre
      exact ⟨z,List.mem_cons_of_mem _ mem,rest⟩
    · have inside (v : S) (hv : v ∈ I ∨ v ∈ w) : v ∈ I ∪ D := by
        rcases hv with m|m
        · exact mem_union_left _ m
        · by_contra nope
          exact pre ⟨v,m,nope⟩
      obtain ⟨e,mem,n⟩ := outside
      rcases List.mem_cons.mp mem with eq|old
      · subst e
        exact ⟨h,List.mem_cons_self,n,a,inside a ha,b,inside b hb,step⟩
      · exact False.elim (pre ⟨e,old,n⟩)

theorem price {I D : Finset S} {w : List S} :
    D.card + (w.toFinset \ (I ∪ D)).card ≤ w.length + (D \ w.toFinset).card := by
  classical
  let A := D ∩ w.toFinset
  let B := w.toFinset \ (I ∪ D)
  have hA : A ⊆ D := inter_subset_left
  have rest : D \ A = D \ w.toFinset := by
    ext x
    simp [A] <;> tauto
  have budget := card_sdiff_add_card_eq_card hA
  rw [rest] at budget
  have dis : Disjoint A B := disjoint_left.mpr (by
    intro x hx hB
    exact (mem_sdiff.mp hB).2 (mem_union_right _ (mem_inter.mp hx).1))
  have both : A ∪ B ⊆ w.toFinset := by
    intro x hx
    exact (mem_union.mp hx).elim (fun h => (mem_inter.mp h).2) (fun h => (mem_sdiff.mp h).1)
  have bound := card_le_card both
  rw [card_union_of_disjoint dis] at bound
  have total := w.toFinset_card_le
  change D.card + B.card ≤ _ 
  omega

theorem fixedOmissions {I D : Finset S} {op : S → S → S → Prop}
    {w : List S} (tape : Tape I op w) {goal : S} (out : goal ∈ w) :
    ∃ lost extra : Finset S, lost ⊆ D ∧ Disjoint extra (I ∪ D) ∧
      D.card + extra.card ≤ w.length + lost.card ∧
      Reach I ((D \ lost) ∪ extra ∪ I) op goal := by
  classical
  refine ⟨D \ w.toFinset, w.toFinset \ (I ∪ D),sdiff_subset,?_,price,?_⟩
  · exact disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  · apply toReach tape _ goal out
    intro x hx
    have mem : x ∈ w.toFinset := List.mem_toFinset.mpr hx
    by_cases hi : x ∈ I
    · exact mem_union_right _ hi
    · apply mem_union_left
      by_cases hd : x ∈ D
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hd,fun k => (mem_sdiff.mp k).2 mem⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem,fun k => (mem_union.mp k).elim hi hd⟩)

theorem table {I allow : Finset S} {op : S → S → S → Prop}
    {V : Type} (keep : V → S → Prop)
    (inputs : ∀ v i, i ∈ I → keep v i)
    (closed : ∀ v a b h, h ∈ allow → op a b h → keep v a → keep v b → keep v h)
    {h : S} (r : Reach I allow op h) (v : V) : keep v h := by
  induction r with
  | input m => exact inputs _ _ m
  | next x y m opg ih jh => exact closed _ _ _ _ m opg ih jh

end FreshOmissions
