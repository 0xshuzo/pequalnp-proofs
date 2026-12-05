import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25063_aux

theorem main :
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    ∀ (a b : Fin 3) (K : Finset (Fin s)), a ≠ b →
    (∀ x ∈ K, c x = a ∨ c x = b) →
    (∀ x y, x ∈ K → Adj x y → (c y = a ∨ c y = b) → y ∈ K) →
    K = ∅ ∨ ∀ x, (c x = a ∨ c x = b) → x ∈ K := by
  intro s Adj hsym c hc huniq a b K hab hK hcl
  by_contra hcon
  push_neg at hcon
  obtain ⟨hne, x, hx, hxK⟩ := hcon
  obtain ⟨z, hz⟩ := hne
  have hsw : ∀ u, u ∈ K → (Equiv.swap a b (c u) = a ∨ Equiv.swap a b (c u) = b) := by
    intro u hu
    rcases hK u hu with h1 | h1 <;> rw [h1]
    · rw [Equiv.swap_apply_left]; exact Or.inr rfl
    · rw [Equiv.swap_apply_right]; exact Or.inl rfl
  have hprop : ∀ u v, Adj u v →
      (if u ∈ K then Equiv.swap a b (c u) else c u) ≠ (if v ∈ K then Equiv.swap a b (c v) else c v) := by
    intro u v huv
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
    · rw [if_pos hu, if_pos hv]
      exact fun h => hc u v huv ((Equiv.swap a b).injective h)
    · rw [if_pos hu, if_neg hv]
      have hcv : ¬ (c v = a ∨ c v = b) := fun h => hv (hcl u v hu huv h)
      intro h
      have := hsw u hu
      rw [h] at this
      exact hcv this
    · rw [if_neg hu, if_pos hv]
      have hcu : ¬ (c u = a ∨ c u = b) := fun h => hu (hcl v u hv (hsym u v huv) h)
      intro h
      have := hsw v hv
      rw [← h] at this
      exact hcu this
    · rw [if_neg hu, if_neg hv]
      exact hc u v huv
  obtain ⟨π, hπ⟩ := huniq _ hprop
  have h1 := hπ z
  have h2 := hπ x
  rw [if_pos hz] at h1
  rw [if_neg hxK] at h2
  rcases hK z hz with hz1 | hz1 <;> rcases hx with hx1 | hx1 <;> rw [hz1] at h1 <;> rw [hx1] at h2
  · rw [Equiv.swap_apply_left] at h1
    exact hab (h2.trans h1.symm)
  · rw [Equiv.swap_apply_left] at h1
    exact hab (π.injective (h1.symm.trans h2))
  · rw [Equiv.swap_apply_right] at h1
    exact hab (π.injective (h2.symm.trans h1))
  · rw [Equiv.swap_apply_right] at h1
    exact hab (h1.trans h2.symm)

end PEqualNP.Outside.L_lib_25063_aux

theorem PEqualNP.Outside.L_lib_25063 :
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    ∀ (a b : Fin 3) (K : Finset (Fin s)), a ≠ b →
    (∀ x ∈ K, c x = a ∨ c x = b) →
    (∀ x y, x ∈ K → Adj x y → (c y = a ∨ c y = b) → y ∈ K) →
    K = ∅ ∨ ∀ x, (c x = a ∨ c x = b) → x ∈ K := by
  exact PEqualNP.Outside.L_lib_25063_aux.main
