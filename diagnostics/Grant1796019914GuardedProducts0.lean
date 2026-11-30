import PEqualNP.Defs

namespace Grant1796019914.GuardedProducts

variable {V I : Type*}

def Raw (U X : Set V) : Prop := ∃ v, v ∈ U ∧ v ∈ X

def Down (P : Set V → Prop) : Prop :=
  ∀ ⦃X Y : Set V⦄, X ⊆ Y → P Y → P X

def mixed (base : Set V → Prop) (U W : I → Set V)
    (A B : I → Set V → Prop) (X : Set V) : Prop :=
  base X ∨ ∃ i, (Raw (U i) X ∨ A i X) ∧ (Raw (W i) X ∨ B i X)

def plain (base : Set V → Prop) (U W : I → Set V) (X : Set V) : Prop :=
  base X ∨ ∃ i, Raw (U i) X ∧ Raw (W i) X

theorem erase (base : Set V → Prop) (U W : I → Set V)
    (A B : I → Set V → Prop) (hA : ∀ i, Down (A i)) (hB : ∀ i, Down (B i))
    (h0 : ¬ mixed base U W A B ∅)
    (h1 : ∀ v, ¬ mixed base U W A B {v})
    (X : Set V) : mixed base U W A B X ↔ plain base U W X := by
  constructor
  · rintro (hb | ⟨i, hL, hR⟩)
    · exact Or.inl hb
    · rcases hL with hL | hL <;> rcases hR with hR | hR
      · exact Or.inr ⟨i, hL, hR⟩
      · obtain ⟨v, hv, hx⟩ := hL
        have hs : ({v} : Set V) ⊆ X := Set.singleton_subset_iff.mpr hx
        exact (h1 v (Or.inr ⟨i, Or.inl ⟨v, hv, Set.mem_singleton v⟩,
          Or.inr (hB i hs hR)⟩)).elim
      · obtain ⟨v, hv, hx⟩ := hR
        have hs : ({v} : Set V) ⊆ X := Set.singleton_subset_iff.mpr hx
        exact (h1 v (Or.inr ⟨i, Or.inr (hA i hs hL),
          Or.inl ⟨v, hv, Set.mem_singleton v⟩⟩)).elim
      · exact (h0 (Or.inr ⟨i, Or.inr (hA i (Set.empty_subset X) hL),
          Or.inr (hB i (Set.empty_subset X) hR)⟩)).elim
  · rintro (hb | ⟨i, hL, hR⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨i, Or.inl hL, Or.inl hR⟩

end Grant1796019914.GuardedProducts
