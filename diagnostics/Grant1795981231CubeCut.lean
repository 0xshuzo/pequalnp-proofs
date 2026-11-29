import PEqualNP.Defs

namespace Cut9815
abbrev Code := Fin 16
def leBits (a b : Nat) : Prop := a &&& b = a
instance (a b : Nat) : Decidable (leBits a b) := inferInstanceAs (Decidable (_ = _))
def upper (s : Finset Nat) (p : Nat) := s.filter (leBits p)
def lower (s : Finset Nat) (p : Nat) := s.filter (fun q => leBits q p)
def ranks (s : Finset Nat) := s.filter (fun p => 8 ≤ (upper s p).card ∧ 2 ≤ (lower s p).card)

theorem saturated {s : Finset Nat} (dec : Code → Nat)
    (covered : s ⊆ Finset.univ.image dec) (large : 16 ≤ s.card)
    (mono : ∀ a b : Code, leBits a.val b.val → leBits (dec a) (dec b)) :
    2 ≤ (ranks s).card := by
  classical
  have top : (Finset.univ.image dec).card ≤ 16 := by
    simpa using (Finset.card_image_le (f := dec) (s := (Finset.univ : Finset Code)))
  have eq := Finset.eq_of_subset_of_card_le covered (le_trans top large)
  have full : (Finset.univ.image dec).card = (Finset.univ : Finset Code).card := by
    rw [← eq]
    have small := le_trans (Finset.card_le_card covered) top
    simpa using Nat.le_antisymm small large
  have inj : Function.Injective dec := by
    have f := Finset.card_image_iff.mp full
    intro a b h
    exact f (Finset.mem_univ a) (Finset.mem_univ b) h
  have inside (a : Code) : dec a ∈ s := by rw [eq]; exact Finset.mem_image_of_mem dec (Finset.mem_univ a)
  have count (a : Code) (up dn : Finset Code)
      (up8 : 8 ≤ up.card) (dn2 : 2 ≤ dn.card)
      (hu : ∀ b ∈ up, leBits a.val b.val) (hd : ∀ b ∈ dn, leBits b.val a.val) : dec a ∈ ranks s := by
    have U : up.image dec ⊆ upper s (dec a) := by
      intro v hv
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨inside b,mono _ _ (hu _ hb)⟩
    have D : dn.image dec ⊆ lower s (dec a) := by
      intro v hv
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨inside b,mono _ _ (hd _ hb)⟩
    have u := Finset.card_le_card U
    have d := Finset.card_le_card D
    rw [Finset.card_image_of_injective _ inj] at u
    rw [Finset.card_image_of_injective _ inj] at d
    exact Finset.mem_filter.mpr ⟨inside _, le_trans up8 u, le_trans dn2 d⟩
  have a : dec 1 ∈ ranks s := count 1 {1,3,5,7,9,11,13,15} {0,1}
    (by decide) (by decide) (by decide) (by decide)
  have b : dec 2 ∈ ranks s := count 2 {2,3,6,7,10,11,14,15} {0,2}
    (by decide) (by decide) (by decide) (by decide)
  have different : dec 1 ≠ dec 2 := fun h => (by decide : (1 : Code) ≠ 2) (inj h)
  have sub : ({dec 1,dec 2} : Finset Nat) ⊆ ranks s := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact a
    · exact b
  simpa [different] using Finset.card_le_card sub
end Cut9815
