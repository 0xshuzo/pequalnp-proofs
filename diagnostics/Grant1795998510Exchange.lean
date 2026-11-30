import Mathlib

namespace MatchingExchange
open Finset
variable {E F : Type} [DecidableEq E] [DecidableEq F]

noncomputable def neighbors (A : Finset E) (R : E → F → Prop) (S : Finset F) : Finset E := by
  classical
  exact A.filter fun a => ∃ b ∈ S, R a b

theorem neighbor_iff {A : Finset E} {R : E → F → Prop} {S : Finset F} {a : E} :
    a ∈ neighbors A R S ↔ a ∈ A ∧ ∃ b ∈ S, R a b := by
  classical
  exact mem_filter

theorem neighborhood {A : Finset E} {B C : Finset F} {R : E → F → Prop}
    (h : B ⊆ C) : neighbors A R B ⊆ neighbors A R C := by
  intro a ha
  obtain ⟨hm,b,hb,hr⟩ := neighbor_iff.mp ha
  exact neighbor_iff.mpr ⟨hm,b,h hb,hr⟩

-- A minimal deficient set has the same neighborhood after erasing any one member.
theorem hallAtom (A : Finset E) (B : Finset F) (R : E → F → Prop) (more : A.card < B.card) :
    ∃ S ⊆ B, (neighbors A R S).card + 1 = S.card ∧
      ∀ b ∈ S, neighbors A R (S.erase b) = neighbors A R S := by
  classical
  let pool := B.powerset.filter fun S => (neighbors A R S).card < S.card
  have all : B ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (fun _ hx => hx),
    lt_of_le_of_lt (card_le_card (show neighbors A R B ⊆ A from fun a ha => (neighbor_iff.mp ha).1)) more⟩
  obtain ⟨S,hs,least⟩ := exists_min_image pool Finset.card ⟨B,all⟩
  obtain ⟨sub,small⟩ := mem_filter.mp hs
  have hb := mem_powerset.mp sub
  have saturated (b : F) (mem : b ∈ S) :
      (S.erase b).card ≤ (neighbors A R (S.erase b)).card := by
    by_contra! smaller
    have incl : S.erase b ⊆ B := (erase_subset _ _).trans hb
    have hmin := least (S.erase b) (mem_filter.mpr ⟨mem_powerset.mpr incl,smaller⟩)
    have hcard := card_erase_add_one mem
    omega
  have nonempty : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨b,mem⟩ := nonempty
  have unique (z : F) (hz : z ∈ S) : neighbors A R (S.erase z) = neighbors A R S := by
    have incl := neighborhood (A:=A) (R:=R) (erase_subset z S)
    have c := saturated z hz
    have p := card_erase_add_one hz
    exact eq_of_subset_of_card_le incl (by omega)
  have c := saturated b mem
  rw [unique b mem] at c
  have p := card_erase_add_one mem
  exact ⟨S,hb,by omega,unique⟩

theorem saturatedExchange (A : Finset E) (B : Finset F) (R : E → F → Prop)
    (more : A.card < B.card)
    (limited : ∀ a ∈ A, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      R a x → R a y → R a z → x = y ∨ x = z ∨ y = z) :
    ∃ S ⊆ B, ∃ T ⊆ A, T.card + 1 = S.card ∧
      (∀ a ∈ A \ T, ∀ b ∈ S, ¬ R a b) ∧
      (∀ a ∈ T, ∀ b ∈ B \ S, ¬ R a b) := by
  obtain ⟨S,hS,hcard,eq⟩ := hallAtom A B R more
  refine ⟨S,hS,neighbors A R S,fun a ha => (neighbor_iff.mp ha).1,hcard,?_,?_⟩
  · intro a ha b hb hr
    exact (mem_sdiff.mp ha).2 (neighbor_iff.mpr ⟨(mem_sdiff.mp ha).1,b,hb,hr⟩)
  · intro a ha b hb hr
    obtain ⟨hA,x,hx,hax⟩ := neighbor_iff.mp ha
    have hmore : a ∈ neighbors A R (S.erase x) := by rw [eq x hx]; exact ha
    obtain ⟨_,y,hy,hay⟩ := neighbor_iff.mp hmore
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    obtain ⟨hb',hout⟩ := mem_sdiff.mp hb
    rcases limited a hA x (hS hx) y (hS hy') b hb' hax hay hr with ex|ex|ex
    · exact hne ex.symm
    · exact hout (ex ▸ hx)
    · exact hout (ex ▸ hy')

end MatchingExchange
