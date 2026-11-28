import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace Probe60323
open Finset
section
variable {α : Type*} [DecidableEq α]
def MaximalIn (Ω : Finset α) (P : Finset α → Prop) (s : Finset α) : Prop :=
  s ⊆ Ω ∧ P s ∧ ∀ x ∈ Ω, x ∉ s → ¬P (insert x s)

theorem extend {Ω : Finset α} {P : Finset α → Prop} (hered : ∀ {a b}, a ⊆ b → P b → P a)
    {s : Finset α} (hs : s ⊆ Ω) (ok : P s) : ∃ y, MaximalIn Ω P y ∧ s ⊆ y := by
  classical
  let A := Ω.powerset.filter fun y => s ⊆ y ∧ P y
  have h : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,Finset.Subset.rfl,ok⟩
  obtain ⟨y,hy,largest⟩ := A.exists_max_image Finset.card ⟨s,h⟩
  obtain ⟨hΩ,sub,Py⟩ := Finset.mem_filter.mp hy
  refine ⟨y,⟨Finset.mem_powerset.mp hΩ,Py,?_⟩,sub⟩
  intro x hx nx good
  have member : insert x y ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx (Finset.mem_powerset.mp hΩ)),
      sub.trans (Finset.subset_insert _ _),good⟩
  have bad := largest _ member
  rw [Finset.card_insert_of_notMem nx] at bad
  omega

theorem erosion {Ω u : Finset α} {e : Nat} {P : Finset α → Prop}
    (hered : ∀ {a b}, a ⊆ b → P b → P a) :
    (∀ s, MaximalIn Ω P s → ∀ E : Finset α, E.card ≤ e → ∀ T ⊆ Ω,
      (P (((u ∩ s) \ E) ∪ T) ↔ T ⊆ s)) ↔
    (∀ s y, MaximalIn Ω P s → MaximalIn Ω P y → y ≠ s →
       e < ((u ∩ s) \ y).card) := by
  classical
  constructor
  · intro robust s y hs hy ne
    by_contra! small
    have kle : (u ∩ s) \ ((u ∩ s) \ y) ⊆ y := by
      intro x hx
      obtain ⟨h,miss⟩ := Finset.mem_sdiff.mp hx
      by_contra ny
      exact miss (Finset.mem_sdiff.mpr ⟨h,ny⟩)
    have united : P (((u ∩ s) \ ((u ∩ s) \ y)) ∪ y) :=
      hered (Finset.union_subset kle Finset.Subset.rfl) hy.2.1
    have ys := (robust s hs _ small y hy.1).mp united
    apply ne
    apply Finset.Subset.antisymm ys
    intro x hx
    by_contra nx
    exact hy.2.2 x (hs.1 hx) nx (hered (Finset.insert_subset hx ys) hs.2.1)
  · intro sep s hs E he T hT
    constructor
    · intro serves
      have coreΩ : (u ∩ s) \ E ⊆ Ω := fun x hx => hs.1 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
      obtain ⟨y,hy,hsub⟩ := extend hered (Finset.union_subset coreΩ hT) serves
      have eq : y = s := by
        by_contra ne
        have contained : (u ∩ s) \ y ⊆ E := by
          intro x hx
          obtain ⟨good,nx⟩ := Finset.mem_sdiff.mp hx
          by_contra miss
          exact nx (hsub (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨good,miss⟩)))
        have big := sep s y hs hy ne
        have sm := Finset.card_le_card contained
        omega
      subst y
      exact fun x hx => hsub (Finset.mem_union_right _ hx)
    · intro sub
      exact hered (Finset.union_subset (fun x hx => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2) sub) hs.2.1
end
end Probe60323
