import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24562 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    ∃ w : (Fin n → Fin 3) → ℚ,
      (∀ c, 0 ≤ w c) ∧
      (∀ c, w c ≠ 0 → ∀ u v, adj u v = true → c u ≠ c v) ∧
      (∑ c, w c) = 1 ∧
      ∀ (v : Fin n) (k : Fin 3), (∑ c, if c v = k then w c else 0) = (1 : ℚ) / 3
  ) := by
  intro n adj ⟨c0, hc0⟩
  classical
  refine ⟨fun c => ∑ j : Fin 3, if c = (fun x => c0 x + j) then (1/3 : ℚ) else 0, ?_, ?_, ?_, ?_⟩
  · intro c
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  · intro c hc u v huv
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hcj : c = fun x => c0 x + j := by
      by_contra h; exact hj (by simp [h])
    subst hcj
    intro h
    exact hc0 u v huv (add_right_cancel h)
  · rw [Finset.sum_comm]
    simp
  · intro v k
    have key : ∀ c : Fin n → Fin 3,
        (if c v = k then ∑ j : Fin 3, (if c = (fun x => c0 x + j) then (1/3 : ℚ) else 0) else 0) =
        ∑ j : Fin 3, if c = (fun x => c0 x + j) then (if c0 v + j = k then (1/3 : ℚ) else 0) else 0 := by
      intro c
      split_ifs with h
      · apply Finset.sum_congr rfl; intro j _; split_ifs with h1 h2 <;> simp_all
      · symm; apply Finset.sum_eq_zero; intro j _; split_ifs with h1 h2 <;> simp_all
    simp only [key]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Fin.sum_univ_three]
    generalize c0 v = a
    fin_cases a <;> fin_cases k <;> simp
