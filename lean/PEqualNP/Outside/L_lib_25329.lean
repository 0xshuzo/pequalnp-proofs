import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25329 : (
  ∀ k : ℕ, 1 ≤ k →
    let sp : Fin (2 * k + 1) → Fin (2 * k + 1) → Bool := fun (u v : Fin (2 * k + 1)) =>
        if u ≠ v ∧ ((u.val ≤ k ∧ v.val ≤ k ∧ ¬ (u.val = 0 ∧ v.val = 1) ∧ ¬ (u.val = 1 ∧ v.val = 0)) ∨
            ((u.val = 0 ∨ k < u.val) ∧ (v.val = 0 ∨ k < v.val) ∧
              ¬ (u.val = 0 ∧ v.val = k + 1) ∧ ¬ (u.val = k + 1 ∧ v.val = 0)) ∨
            (u.val = 1 ∧ v.val = k + 1) ∨ (u.val = k + 1 ∧ v.val = 1)) then true else false
    ∃ (f1 f2 : Fin (k + 1) → Fin (2 * k + 1)) (x1 y1 x2 y2 : Fin (k + 1)),
      x1 ≠ y1 ∧ x2 ≠ y2 ∧ f1 x1 = f2 x2 ∧
      (∀ u v : Fin (k + 1), u ≠ v → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → sp (f1 u) (f1 v) = true) ∧
      (∀ u v : Fin (k + 1), u ≠ v → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → sp (f2 u) (f2 v) = true) ∧
      sp (f1 y1) (f2 y2) = true
  ) := by
  intro k hk
  dsimp only
  refine ⟨fun u => ⟨u.val, by omega⟩, fun u => ⟨if u.val = 0 then 0 else u.val + k, by split_ifs <;> omega⟩,
    ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
    by simp [Fin.ext_iff], ?_, ?_, ?_⟩
  · intro u v huv h1 h2
    have hu := u.isLt
    have hv := v.isLt
    simp only [Fin.ext_iff, ne_eq] at huv h1 h2 ⊢
    rw [if_pos (by omega)]
  · intro u v huv h1 h2
    have hu := u.isLt
    have hv := v.isLt
    simp only [Fin.ext_iff, ne_eq] at huv h1 h2 ⊢
    split_ifs with c1 c2 c3 <;> first | rfl | (exfalso; omega)
  · simp only [Fin.ext_iff]
    rw [if_pos (by simp; omega)]
