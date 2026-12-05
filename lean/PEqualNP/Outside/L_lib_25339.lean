import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25339_aux

open PEqualNP.UniformTemplate

theorem main :
  ∀ (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ),
    (∀ t ∈ cl, t.1 < 3 + nv ∧ t.2.1 < 3 + nv ∧ t.2.2 < 3 + nv ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
    let n : ℕ := 3 + nv + 4 * cl.length;
    let e : ℕ → ℕ → Prop := fun u v =>
      (u < v ∧ v < 3) ∨
      (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
        ((u = t.2.1 ∧ v = 3 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4 * j) ∨ (u = t.1 ∧ v = 4 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4 * j) ∨ (u = t.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.1 ∧ v = 6 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 4 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 6 + nv + 4 * j) ∨ (u = 4 + nv + 4 * j ∧ v = 5 + nv + 4 * j)));
    (∀ u v : ℕ, u < n → v < n → (PEqualNP.UniformTemplate.adj m u v = true ↔ (e u v ∨ e v u))) →
    ∀ u v : ℕ, u < 3 + nv → v < 3 + nv →
      (PEqualNP.UniformTemplate.adj m u v = true ↔ (u < 3 ∧ v < 3 ∧ u ≠ v)) := by
  intro nv cl m _
  dsimp only
  intro hadj u v hu hv
  rw [hadj u v (by omega) (by omega)]
  constructor
  · rintro ((⟨huv, hv3⟩ | ⟨j, t, _, h⟩) | (⟨hvu, hu3⟩ | ⟨j, t, _, h⟩))
    · exact ⟨by omega, hv3, by omega⟩
    · omega
    · exact ⟨hu3, by omega, by omega⟩
    · omega
  · rintro ⟨hu3, hv3, hne⟩
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl (Or.inl ⟨h, hv3⟩)
    · exact Or.inr (Or.inl ⟨h, hu3⟩)

end PEqualNP.Outside.L_lib_25339_aux

theorem PEqualNP.Outside.L_lib_25339 :
  ∀ (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ),
    (∀ t ∈ cl, t.1 < 3 + nv ∧ t.2.1 < 3 + nv ∧ t.2.2 < 3 + nv ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
    let n : ℕ := 3 + nv + 4 * cl.length;
    let e : ℕ → ℕ → Prop := fun u v =>
      (u < v ∧ v < 3) ∨
      (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
        ((u = t.2.1 ∧ v = 3 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4 * j) ∨ (u = t.1 ∧ v = 4 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4 * j) ∨ (u = t.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.1 ∧ v = 6 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 4 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 6 + nv + 4 * j) ∨ (u = 4 + nv + 4 * j ∧ v = 5 + nv + 4 * j)));
    (∀ u v : ℕ, u < n → v < n → (PEqualNP.UniformTemplate.adj m u v = true ↔ (e u v ∨ e v u))) →
    ∀ u v : ℕ, u < 3 + nv → v < 3 + nv →
      (PEqualNP.UniformTemplate.adj m u v = true ↔ (u < 3 ∧ v < 3 ∧ u ≠ v)) := by
  exact PEqualNP.Outside.L_lib_25339_aux.main
