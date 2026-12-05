import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25369 : (
  ∀ (nb ne w : ℕ) (inc : ℕ → ℕ → ℕ) (c c' : ℕ → ℕ),
    (∀ v : ℕ, v ≠ w → c v % 2 = c' v % 2) →
    let L := 2 * ne
    let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
      (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
      (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
      (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
      (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
        (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
         ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
    ∀ x y : ℕ, ¬ (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = w ∧ (y - L) / 8 = w) → (A c x y ↔ A c' x y)
  ) := by
  intro nb ne w inc c c' hc
  dsimp only
  intro x y hxy
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hv : (x - 2 * ne) / 8 ≠ w := fun h => hxy ⟨h1, h2, h, h3.symm.trans h⟩
    have hcv := hc _ hv
    refine ⟨h1, h2, h3, h4, ?_⟩
    rcases h5 with h5 | ⟨h6, h7⟩
    · exact Or.inl h5
    · exact Or.inr ⟨h6, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hv : (x - 2 * ne) / 8 ≠ w := fun h => hxy ⟨h1, h2, h, h3.symm.trans h⟩
    have hcv := hc _ hv
    refine ⟨h1, h2, h3, h4, ?_⟩
    rcases h5 with h5 | ⟨h6, h7⟩
    · exact Or.inl h5
    · exact Or.inr ⟨h6, by omega⟩
