import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_724 : ∀ (n : ℕ) (P : List Bool → Prop), (∀ ys : List Bool, ys.length = n → P ys) ↔ ∀ x : Fin n → Bool, P (List.ofFn x) := by
  intro n P
  constructor
  · intro h x
    exact h (List.ofFn x) (by simp [List.length_ofFn])
  · intro h ys h_ys
    have h_surj : ∃ x : Fin n → Bool, ys = List.ofFn x := by
      have h_len : List.length (List.ofFn (fun i : Fin n => ys[i])) = n := by simp [List.length_ofFn]
      have h_eq : ys = List.ofFn (fun i : Fin n => ys[i]) := by
        aesop
      exact ⟨fun i : Fin n => ys[i], h_eq⟩
    obtain ⟨x, rfl⟩ := h_surj
    exact h x
