
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24583 : (
  ∀ (m : ℕ) (T : Finset (Fin (m + 1))),
    let A : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3 × Fin 3 × Fin (m + 1) → Bool := fun x y =>
      decide ((x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1) ∨
        (x = (0, 0, 0) ∧ y = (0, 1, 0)) ∨ (x = (0, 1, 0) ∧ y = (0, 0, 0)));
    let f : (Fin 3 × Fin 3 × Fin (m + 1) → Fin 3) → ℕ := fun d =>
      (Finset.univ.filter (fun e : (Fin 3 × Fin 3 × Fin (m + 1)) × (Fin 3 × Fin 3 × Fin (m + 1)) =>
        A e.1 e.2 = true ∧ d e.1 = d e.2)).card;
    f (fun x => if x.1 = 0 ∧ x.2.1 = 0 then 1
        else if x.1 = 1 ∧ x.2.1 = 1 ∧ x.2.2 ∈ T then 0 else x.1) =
      4 * (m + 1) * (m + 1)
  ) := by
  classical
  intro m T A f
  have hne : ∀ x : Fin (m + 1), ¬ ((if x ∈ T then (0 : Fin 3) else 1) = 2) := by
    intro x; split_ifs <;> decide
  have hne' : ∀ x : Fin (m + 1), ¬ (2 = (if x ∈ T then (0 : Fin 3) else 1)) := by
    intro x; split_ifs <;> decide
  have hc : (∑ x : Fin (m + 1), (if x ∈ T then (0 : ℕ) else 1)) + T.card = m + 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
      (fun x => x ∈ T)
    rw [Finset.card_filter, Finset.card_filter] at h
    have e1 : (∑ x : Fin (m + 1), if x ∈ T then (1 : ℕ) else 0) = T.card := by simp
    have e2 : (∑ x : Fin (m + 1), if ¬ x ∈ T then (1 : ℕ) else 0)
        = ∑ x : Fin (m + 1), (if x ∈ T then (0 : ℕ) else 1) := by
      apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp_all
    rw [e1, e2] at h
    simpa [add_comm] using h
  have hs : ∀ x : Fin (m + 1), ((if x ∈ T then 0 else m + 1) + (if x ∈ T then m + 1 else 0) : ℕ) = m + 1 := by
    intro x; split_ifs <;> simp
  simp only [f, A, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [Prod.ext_iff, hne, hne', hs]
  nlinarith [congrArg (fun t => (m + 1) * t) hc]
