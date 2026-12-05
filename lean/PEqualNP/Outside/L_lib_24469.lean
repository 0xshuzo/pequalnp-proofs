import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24469 : (
  ∀ (p c : ℕ), 2 ≤ p → ∀ f : (Fin p → Fin 3) → Fin c,
    (∀ x y : Fin p → Fin 3, (∀ i, x i ≠ y i) → f x ≠ f y) →
    ¬ (∀ x : Fin p → Fin 3, f (fun i => x (finRotate p i)) = f x)
  ) := by
  intro p c hp f hf hr
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  let x : Fin (n+2) → Fin 3 := fun i =>
    if i.val = n + 1 then 2 else if i.val % 2 = 0 then 0 else 1
  have key : ∀ i, x i ≠ x (finRotate (n+2) i) := by
    intro i
    rw [finRotate_apply]
    by_cases h : i.val = n + 1
    · have h0 : i + 1 = 0 := by
        apply Fin.ext
        simp [Fin.val_add, h]
      rw [h0]
      simp [x, h]
    · have h1 : (i + 1 : Fin (n+2)).val = i.val + 1 := by
        apply Fin.val_add_one_of_lt
        rw [Fin.lt_def]; simp; omega
      simp only [x, h1]
      by_cases h2 : i.val + 1 = n + 1
      · simp [h, h2]
        split_ifs <;> simp_all <;> omega
      · simp only [h, h2, if_false]
        split_ifs <;> simp_all <;> omega
  exact hf x _ key (hr x).symm
