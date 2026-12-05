import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25072 : ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
  (∀ x y, Adj x y → Adj y x) →
  ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
  (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
    ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
  ∀ u v : Fin s, u ≠ v →
  (c u = c v → ¬ ∃ c' : Fin s → Fin 3,
      ∀ x y, (Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) → c' x ≠ c' y) ∧
  (c u ≠ c v →
    (∀ x y, (Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) → c x ≠ c y) ∧
    ∀ c' : Fin s → Fin 3,
      (∀ x y, (Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ w, c' w = π (c w)) := by
  intro s Adj _hsym c hc huniq u v huv
  refine ⟨?_, ?_⟩
  · rintro hcuv ⟨c', hc'⟩
    obtain ⟨π, hπ⟩ := huniq c' (fun x y h => hc' x y (Or.inl h))
    exact hc' u v (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [hπ u, hπ v, hcuv])
  · intro hne
    refine ⟨?_, ?_⟩
    · rintro x y (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hc x y h
      · exact hne
      · exact fun h => hne h.symm
    · intro c' hc'
      exact huniq c' (fun x y h => hc' x y (Or.inl h))
