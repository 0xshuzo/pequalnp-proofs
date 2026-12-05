import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25368 : (
  ∀ (nb ne j0 : ℕ) (inc : ℕ → ℕ → ℕ),
    let L := 2 * ne
    let tog : ℕ → ℕ → ℕ := fun p e => if e / p % 2 = 0 then e + p else e - p
    let fl : ℕ → ℕ := fun x =>
      if x < L then (if x / 2 = j0 then (if x % 2 = 0 then x + 1 else x - 1) else x)
      else L + (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = j0 then tog 1 (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0 then tog 2 (x - L) else x - L) else (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0 then tog 2 (x - L) else x - L))
    ∀ x : ℕ, x < L + 8 * nb →
      fl x < L + 8 * nb ∧ fl (fl x) = x ∧ (fl x < L ↔ x < L) ∧ (L ≤ x → (fl x - L) / 8 = (x - L) / 8)
  ) := by
  intro nb ne j0 inc L tog fl x hx
  have core : ∀ (y : ℕ) (pa pb : Prop) [Decidable pa] [Decidable pb],
      (if pa then tog 1 (if pb then tog 2 y else y) else (if pb then tog 2 y else y)) / 8 = y / 8 ∧
      (if pa then tog 1 (if pb then tog 2 y else y) else (if pb then tog 2 y else y)) / 4 % 2 = y / 4 % 2 ∧
      (if pa then tog 1 (if pb then tog 2 (if pa then tog 1 (if pb then tog 2 y else y) else (if pb then tog 2 y else y)) else (if pa then tog 1 (if pb then tog 2 y else y) else (if pb then tog 2 y else y))) else (if pb then tog 2 (if pa then tog 1 (if pb then tog 2 y else y) else (if pb then tog 2 y else y)) else (if pa then tog 1 (if pb then tog 2 y else y) else (if pb then tog 2 y else y)))) = y := by
    intro y pa pb _ _
    simp only [tog]
    split_ifs <;> omega
  by_cases hxL : x < L
  · have h1 : fl x = if x / 2 = j0 then (if x % 2 = 0 then x + 1 else x - 1) else x := by
      simp only [fl, hxL, if_true]
    have h2 : fl x < L := by
      rw [h1]; split_ifs <;> omega
    refine ⟨by rw [h1]; split_ifs <;> omega, ?_, ⟨fun _ => hxL, fun _ => h2⟩, fun h => absurd hxL (by omega)⟩
    have h3 : fl (fl x) = if fl x / 2 = j0 then (if fl x % 2 = 0 then fl x + 1 else fl x - 1) else fl x := by
      simp only [fl, h2, if_true]
    rw [h3, h1]
    split_ifs <;> omega
  · obtain ⟨y, rfl⟩ : ∃ y, x = L + y := ⟨x - L, by omega⟩
    have key : ∀ y : ℕ, fl (L + y) = L + (if inc (y/8) (2*(y/4%2)+1) = j0 then tog 1 (if inc (y/8) (2*(y/4%2)) = j0 then tog 2 y else y) else (if inc (y/8) (2*(y/4%2)) = j0 then tog 2 y else y)) := by
      intro y
      have : ¬ (L + y < L) := by omega
      simp only [fl, this, if_false, Nat.add_sub_cancel_left]
    obtain ⟨c1, c2, c3⟩ := core y (inc (y/8) (2*(y/4%2)+1) = j0) (inc (y/8) (2*(y/4%2)) = j0)
    have e1 := key y
    set y' := (if inc (y/8) (2*(y/4%2)+1) = j0 then tog 1 (if inc (y/8) (2*(y/4%2)) = j0 then tog 2 y else y) else (if inc (y/8) (2*(y/4%2)) = j0 then tog 2 y else y)) with hy'
    have e2 : fl (fl (L + y)) = L + y := by
      rw [e1, key y']
      rw [c1, c2]
      exact congrArg (L + ·) c3
    have hy8 : y < 8 * nb := by omega
    have hlt : y' < 8 * nb := by
      have : y' / 8 = y / 8 := c1
      omega
    refine ⟨by rw [e1]; omega, e2, ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩, fun _ => ?_⟩
    rw [e1]
    simp only [Nat.add_sub_cancel_left]
    exact c1
