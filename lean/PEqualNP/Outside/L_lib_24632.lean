import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24632 : (∀ p : ℕ, 3 ≤ p →
  let w1 : Fin (p + 1) → Fin (p + 1) → Bool := fun (u v : Fin (p + 1)) =>
      if u ≠ v ∧ (u.val = p ∨ v.val = p ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 0 ∧ v.val + 1 = p) ∨ (v.val = 0 ∧ u.val + 1 = p)) then true else false
  let w2 : Fin (p + 3) → Fin (p + 3) → Bool := fun (u v : Fin (p + 3)) =>
      if u ≠ v ∧ (u.val = p + 2 ∨ v.val = p + 2 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 0 ∧ v.val + 1 = p + 2) ∨ (v.val = 0 ∧ u.val + 1 = p + 2)) then true else false
  ∃ (f1 : Fin (p + 1) → Fin (p + 3)) (f2 : Fin 4 → Fin (p + 3)) (x1 y1 : Fin (p + 1)) (x2 y2 : Fin 4),
    w1 x1 y1 = true ∧ x2 ≠ y2 ∧ f1 x1 = f2 x2 ∧
    (∀ u v, w1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → w2 (f1 u) (f1 v) = true) ∧
    (∀ u v : Fin 4, u ≠ v → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → w2 (f2 u) (f2 v) = true) ∧
    w2 (f1 y1) (f2 y2) = true) := by
  intro p hp
  dsimp only
  let f1 : Fin (p + 1) → Fin (p + 3) := fun x => ⟨if x.val = p then p + 2 else x.val, by have := x.isLt; split_ifs <;> omega⟩
  let f2 : Fin 4 → Fin (p + 3) := ![⟨0, by omega⟩, ⟨p+1, by omega⟩, ⟨p, by omega⟩, ⟨p+2, by omega⟩]
  refine ⟨f1, f2, ⟨0, by omega⟩, ⟨p-1, by omega⟩, 0, 2, ?_⟩
  simp only [ite_eq_iff, Bool.true_eq_false, Bool.false_eq_true, and_true, and_false, or_false, not_false_eq_true, Fin.ext_iff]
  constructor
  · constructor
    · intro he
      have heval := congrArg Fin.val he
      dsimp at heval
      omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩))))
  constructor
  · decide
  constructor
  · simp [f1, f2]; omega
  constructor
  · intro u v huv hxy hyx
    have hu := u.isLt
    have hv := v.isLt
    have huv' : u.val ≠ v.val := fun h => huv.1 (Fin.ext h)
    dsimp [f1]
    constructor
    · intro he
      have heval := congrArg Fin.val he
      dsimp at heval
      split_ifs at heval <;> omega
    · split_ifs <;> omega
  constructor
  · intro u v huv hxy hyx
    fin_cases u <;> fin_cases v <;> simp_all [f2, Fin.ext_iff] <;> omega
  · simp [f1, f2, Fin.ext_iff]
    split_ifs <;> omega
