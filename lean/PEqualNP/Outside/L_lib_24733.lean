import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24733_aux

theorem forward (n : ℕ) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (htr : ∀ x y z, adj x y = false → adj y z = false → adj x z = false) :
    ∀ u v, adj u v = false → ∀ w, adj u w = adj v w := by
  intro u v huv w
  have hvu : adj v u = false := by rw [hsym]; exact huv
  cases h1 : adj u w <;> cases h2 : adj v w
  · rfl
  · have h3 := htr v u w hvu h1
    rw [h2] at h3
    exact h3.symm
  · have h3 := htr u v w huv h2
    rw [h1] at h3
    exact h3
  · rfl

theorem backward (n : ℕ) (adj : Fin n → Fin n → Bool)
    (H : ∀ u v, adj u v = false → ∀ w, adj u w = adj v w) :
    ∀ x y z, adj x y = false → adj y z = false → adj x z = false := by
  intro x y z hxy hyz
  rw [H x y hxy z]
  exact hyz

end PEqualNP.Outside.L_lib_24733_aux

theorem PEqualNP.Outside.L_lib_24733 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  ((∀ x y z, adj x y = false → adj y z = false → adj x z = false) ↔
   (∀ u v, adj u v = false → ∀ w, adj u w = adj v w)) := by
  intro n adj hsym _
  exact ⟨PEqualNP.Outside.L_lib_24733_aux.forward n adj hsym,
    PEqualNP.Outside.L_lib_24733_aux.backward n adj⟩
