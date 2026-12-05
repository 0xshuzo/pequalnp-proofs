import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25162_aux

theorem ite_tt {c : Prop} [Decidable c] : ((if c then true else false) = true) ↔ c := by
  by_cases h : c <;> simp [h]

theorem main :
  ∀ a b : ℕ, 3 ≤ a → 3 ≤ b →
    let w1 : Fin (a + 1) → Fin (a + 1) → Bool := fun (u v : Fin (a + 1)) =>
        if u ≠ v ∧ (u.val = a ∨ v.val = a ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
            (u.val = 0 ∧ v.val + 1 = a) ∨ (v.val = 0 ∧ u.val + 1 = a)) then true else false
    let w2 : Fin (b + 1) → Fin (b + 1) → Bool := fun (u v : Fin (b + 1)) =>
        if u ≠ v ∧ (u.val = b ∨ v.val = b ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
            (u.val = 0 ∧ v.val + 1 = b) ∨ (v.val = 0 ∧ u.val + 1 = b)) then true else false
    let w3 : Fin (a + b) → Fin (a + b) → Bool := fun (u v : Fin (a + b)) =>
        if u ≠ v ∧ (u.val + 1 = a + b ∨ v.val + 1 = a + b ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
            (u.val = 0 ∧ v.val + 2 = a + b) ∨ (v.val = 0 ∧ u.val + 2 = a + b)) then true else false
    ∃ (f1 : Fin (a + 1) → Fin (a + b)) (f2 : Fin (b + 1) → Fin (a + b)) (x1 y1 : Fin (a + 1)) (x2 y2 : Fin (b + 1)),
      w1 x1 y1 = true ∧ w2 x2 y2 = true ∧ f1 x1 = f2 x2 ∧
      (∀ u v, w1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → w3 (f1 u) (f1 v) = true) ∧
      (∀ u v, w2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → w3 (f2 u) (f2 v) = true) ∧
      w3 (f1 y1) (f2 y2) = true := by
  intro a b ha hb
  dsimp only
  refine ⟨fun u => ⟨if u.val = a then a + b - 1 else u.val, by have := u.isLt; split <;> omega⟩,
    fun u => ⟨if u.val = b then a + b - 1 else if u.val = 0 then 0 else a + b - 1 - u.val,
      by have := u.isLt; split_ifs <;> omega⟩,
    ⟨0, by omega⟩, ⟨a - 1, by omega⟩, ⟨0, by omega⟩, ⟨b - 1, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ite_tt, ne_eq, Fin.ext_iff, true_and] <;> (try split_ifs) <;> omega
  · simp only [ite_tt, ne_eq, Fin.ext_iff, true_and] <;> (try split_ifs) <;> omega
  · simp only [Fin.ext_iff] <;> (try split_ifs) <;> omega
  · intro u v huv h1 h2
    have hu := u.isLt
    have hv := v.isLt
    simp only [ite_tt, ne_eq, Fin.ext_iff] at huv h1 h2 ⊢
    split_ifs <;> omega
  · intro u v huv h1 h2
    have hu := u.isLt
    have hv := v.isLt
    simp only [ite_tt, ne_eq, Fin.ext_iff] at huv h1 h2 ⊢
    split_ifs <;> omega
  · simp only [ite_tt, ne_eq, Fin.ext_iff, true_and] <;> (try split_ifs) <;> omega

end PEqualNP.Outside.L_lib_25162_aux

theorem PEqualNP.Outside.L_lib_25162 :
  ∀ a b : ℕ, 3 ≤ a → 3 ≤ b →
    let w1 : Fin (a + 1) → Fin (a + 1) → Bool := fun (u v : Fin (a + 1)) =>
        if u ≠ v ∧ (u.val = a ∨ v.val = a ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
            (u.val = 0 ∧ v.val + 1 = a) ∨ (v.val = 0 ∧ u.val + 1 = a)) then true else false
    let w2 : Fin (b + 1) → Fin (b + 1) → Bool := fun (u v : Fin (b + 1)) =>
        if u ≠ v ∧ (u.val = b ∨ v.val = b ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
            (u.val = 0 ∧ v.val + 1 = b) ∨ (v.val = 0 ∧ u.val + 1 = b)) then true else false
    let w3 : Fin (a + b) → Fin (a + b) → Bool := fun (u v : Fin (a + b)) =>
        if u ≠ v ∧ (u.val + 1 = a + b ∨ v.val + 1 = a + b ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
            (u.val = 0 ∧ v.val + 2 = a + b) ∨ (v.val = 0 ∧ u.val + 2 = a + b)) then true else false
    ∃ (f1 : Fin (a + 1) → Fin (a + b)) (f2 : Fin (b + 1) → Fin (a + b)) (x1 y1 : Fin (a + 1)) (x2 y2 : Fin (b + 1)),
      w1 x1 y1 = true ∧ w2 x2 y2 = true ∧ f1 x1 = f2 x2 ∧
      (∀ u v, w1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → w3 (f1 u) (f1 v) = true) ∧
      (∀ u v, w2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → w3 (f2 u) (f2 v) = true) ∧
      w3 (f1 y1) (f2 y2) = true := by
  exact PEqualNP.Outside.L_lib_25162_aux.main
