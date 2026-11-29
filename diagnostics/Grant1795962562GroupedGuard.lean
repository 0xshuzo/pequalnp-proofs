import PEqualNP.Defs

namespace GroupedGuard9737

variable {I H W X : Type} [DecidableEq H] [DecidableEq W]

-- Each active product reads an OR guard at g i. Its additional signal is already
-- sufficient for its other AND operand on every input.
theorem flatten (active : Finset I) (g : I → H) (q : H → W)
    (base : H → X → Prop) (sig : W → X → Prop) (mask : I → X → Prop)
    (law : ∀ i ∈ active, ∀ x, sig (q (g i)) x → mask i x) (x : X) :
    (∃ i ∈ active, (base (g i) x ∨ sig (q (g i)) x) ∧ mask i x) ↔
    (∃ i ∈ active, base (g i) x ∧ mask i x) ∨
    ∃ w ∈ (active.image g).image q, sig w x := by
  constructor
  · rintro ⟨i,hi,h,hm⟩
    rcases h with h | h
    · exact Or.inl ⟨i,hi,h,hm⟩
    · exact Or.inr ⟨q (g i), Finset.mem_image.mpr
        ⟨g i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩, h⟩
  · rintro (⟨i,hi,hb,hm⟩ | ⟨w,hw,hv⟩)
    · exact ⟨i,hi,Or.inl hb,hm⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨i,hi,Or.inr hv,law i hi x hv⟩

-- Existing base, signal and mask wires are charged upstream. Each guard has one
-- paid OR site, each consumer one AND site, and all consumer and exterior terms
-- join in a binary OR tree. Repeated extracted signal labels are charged once.
theorem cost (active : Finset I) (g : I → H) (q : H → W) (upstream exterior : Nat) :
    upstream + active.card + (active.card + exterior + ((active.image g).image q).card - 1) ≤
    upstream + (active.image g).card + active.card + (active.card + exterior - 1) := by
  have h := Finset.card_image_le (s := active.image g) (f := q)
  by_cases small : active.card + exterior = 0
  · have he : active = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he]
  · omega

end GroupedGuard9737
