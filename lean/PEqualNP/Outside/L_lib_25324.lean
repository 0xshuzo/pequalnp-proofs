import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25324 :
∀ (n m r : ℕ) (adj : Fin n → Fin n → Bool) (g : Fin n → Fin m) (h : Fin m → Fin r),
  let T : Fin m → Fin m → Prop := fun s t => ∃ u v : Fin n, g u = s ∧ g v = t ∧ adj u v = true
  ∀ x y : Fin r, (∃ s t : Fin m, h s = x ∧ h t = y ∧ T s t) ↔
    (∃ u v : Fin n, h (g u) = x ∧ h (g v) = y ∧ adj u v = true) := by
  intro n m r adj g h T x y
  constructor
  · rintro ⟨s, t, rfl, rfl, u, v, rfl, rfl, huv⟩
    exact ⟨u, v, rfl, rfl, huv⟩
  · rintro ⟨u, v, rfl, rfl, huv⟩
    exact ⟨g u, g v, rfl, rfl, u, v, rfl, rfl, huv⟩
