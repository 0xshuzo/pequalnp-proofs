
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24554 : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (p : Fin (k + 1) → Fin n),
  (∃ b : Fin n → Bool, ∀ u v, adj u v = true → b u ≠ b v) →
  (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) →
  p 0 = p (Fin.last k) → Even k := by
  intro n k adj p ⟨b, hb⟩ hp h0
  have key : ∀ i (hi : i < k + 1),
      b (p ⟨i, hi⟩) = (b (p 0) ^^ decide (Odd i)) := by
    intro i
    induction i with
    | zero => intro hi; simp
    | succ j ih =>
      intro hi
      have hj : j < k := by omega
      have e := hb _ _ (hp ⟨j, hj⟩)
      have h1 : (⟨j, hj⟩ : Fin k).castSucc = (⟨j, by omega⟩ : Fin (k + 1)) := rfl
      have h2 : (⟨j, hj⟩ : Fin k).succ = (⟨j + 1, hi⟩ : Fin (k + 1)) := rfl
      rw [h1, h2, ih (by omega)] at e
      have hpar : decide (Odd (j + 1)) = !decide (Odd j) := by
        rcases Nat.even_or_odd j with h | h
        · have h3 : Odd (j + 1) := h.add_one
          have h4 : ¬ Odd j := Nat.not_odd_iff_even.mpr h
          simp [h3, h4]
        · have h3 : Even (j + 1) := h.add_one
          have h4 : ¬ Odd (j + 1) := Nat.not_odd_iff_even.mpr h3
          simp [h, h4]
      rw [hpar]
      revert e
      cases b (p ⟨j + 1, hi⟩) <;> cases b (p 0) <;> cases decide (Odd j) <;> simp
  have hk := key k (by omega)
  have hl : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hl, ← h0] at hk
  by_contra hne
  have ho : Odd k := Nat.not_even_iff_odd.mp hne
  simp [ho] at hk
