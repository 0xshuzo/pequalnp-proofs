import Mathlib
namespace MatchingRectangleFloor.SubsetHistogram
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def layer (t : ℕ) : Finset (Finset V) := (univ : Finset V).powersetCard t
theorem mem_layer {S : Finset V} {t : ℕ} : S∈layer t ↔ S.card=t := by simp [layer]

theorem count (B : Finset V) (t s : ℕ) (hs : s≤t) :
    ((layer (V:=V) t).filter (fun S => (S∩B).card=s)).card =
    B.card.choose s * ((univ \ B).card.choose (t-s)) := by
  classical
  let T := B.powersetCard s ×ˢ (univ \ B).powersetCard (t-s)
  let join := fun (p : Finset V × Finset V) => p.1 ∪ p.2
  let split := fun U : Finset V => (U∩B,U\B)
  have sub {p : Finset V × Finset V} (hp : p∈T) :
      p.1⊆B ∧ p.1.card=s ∧ p.2⊆univ\B ∧ p.2.card=t-s := by
    have h := mem_product.mp hp
    exact ⟨(mem_powersetCard.mp h.1).1,(mem_powersetCard.mp h.1).2,mem_powersetCard.mp h.2⟩
  have back {p : Finset V × Finset V} (hp : p∈T) : split (join p)=p := by
    obtain ⟨a,_,b,_⟩ := sub hp
    apply Prod.ext
    · ext x
      change x∈(p.1∪p.2)∩B ↔ x∈p.1
      simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h,hb⟩
        exact h.resolve_right (fun q => (mem_sdiff.mp (b q)).2 hb)
      · intro h;exact ⟨Or.inl h,a h⟩
    · ext x
      change x∈(p.1∪p.2)\B ↔ x∈p.2
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h,hb⟩
        exact h.resolve_left (fun q => hb (a q))
      · intro h;exact ⟨Or.inr h,(mem_sdiff.mp (b h)).2⟩
  have eq : (layer (V:=V) t).filter (fun S => (S∩B).card=s)=T.image join := by
    ext S
    constructor
    · intro h
      obtain ⟨hS,hit⟩ := mem_filter.mp h
      have size := mem_layer.mp hS
      have diff : (S\B).card=t-s := by
        have sum := card_sdiff_add_card_inter S B
        omega
      have subs : S\B⊆univ\B := by intro x hx;exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
      refine mem_image.mpr ⟨split S,mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hit⟩,
        mem_powersetCard.mpr ⟨subs,diff⟩⟩,?_⟩
      ext x
      by_cases b : x∈B <;> simp [split,join,b]
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨a,ax,b,bx⟩ := sub hp
      have dis : Disjoint p.1 p.2 := disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp (b h₂)).2 (a h₁))
      have hsize : (join p).card=t := by change (p.1∪p.2).card=t;rw [card_union_of_disjoint dis,ax,bx];omega
      have overlap : join p∩B=p.1 := congrArg Prod.fst (back hp)
      exact mem_filter.mpr ⟨mem_layer.mpr hsize,overlap ▸ ax⟩
  have inj : Set.InjOn join (T : Set (Finset V × Finset V)) := by
    intro p hp q hq eq
    exact (back hp).symm.trans ((congrArg split eq).trans (back hq))
  rw [eq,Finset.card_image_iff.mpr inj]
  simp [T]

theorem sum (B : Finset V) (t : ℕ) (g : ℕ → ℚ) :
    (∑ U∈layer (V:=V) t,g (U∩B).card) =
      ∑ s∈range (t+1),(B.card.choose s : ℚ)*(((univ\B).card.choose (t-s)) : ℚ)*g s := by
  have each (U : Finset V) (hu : U∈layer t) : (U∩B).card∈range (t+1) := by
    have h := mem_layer.mp hu
    have s : (U∩B).card ≤ U.card := card_le_card inter_subset_left
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ U∈layer (V:=V) t,∑ s∈range (t+1),if (U∩B).card=s then g s else 0 := by
      apply sum_congr rfl
      intro U hU
      simp [each U hU]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      have same : (∑ U∈layer (V:=V) t,if (U∩B).card=s then g s else 0) =
          (∑ _U∈(layer (V:=V) t).filter (fun U => (U∩B).card=s),g s) := by rw [sum_filter]
      rw [same,sum_const,nsmul_eq_mul,count B t s (by have := mem_range.mp hs;omega)]
      push_cast
      ring

end MatchingRectangleFloor.SubsetHistogram
