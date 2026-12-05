import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25318 :
  ∀ (n1 n2 m : ℕ) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m) (x1 : Fin n1) (x2 : Fin n2),
    (∀ u v, f1 u = f1 v → u = v) → (∀ u v, f2 u = f2 v → u = v) →
    f1 x1 = f2 x2 →
    (∀ u v, f1 u = f2 v → u = x1 ∧ v = x2) →
    (∀ a : Fin m, (∃ u, f1 u = a) ∨ ∃ v, f2 v = a) →
    m + 1 = n1 + n2 := by
  intro n1 n2 m f1 f2 x1 x2 hf1 hf2 hx hov hcov
  have hi1 : Function.Injective f1 := by
    intro u v h
    exact hf1 u v h
  have hi2 : Function.Injective f2 := by
    intro u v h
    exact hf2 u v h
  have hU : Finset.univ.image f1 ∪ Finset.univ.image f2 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    rcases hcov a with ⟨u, hu⟩ | ⟨v, hv⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv⟩)
  have hI : Finset.univ.image f1 ∩ Finset.univ.image f2 = {f1 x1} := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      obtain ⟨rfl, -⟩ := hov u v hv.symm
      rfl
    · rintro rfl
      exact ⟨⟨x1, rfl⟩, ⟨x2, hx.symm⟩⟩
  have h := Finset.card_union_add_card_inter (Finset.univ.image f1) (Finset.univ.image f2)
  rw [hU, hI, Finset.card_singleton, Finset.card_image_of_injective _ hi1,
    Finset.card_image_of_injective _ hi2] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h
