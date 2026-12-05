import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24582

private lemma reindex_card1 (m : ℕ) (T : Finset (Fin (m+1))) (x : Fin (m+1)) :
  (Finset.univ.filter (fun y : Fin (m+1) => (x=0 ∧ y=0) ∧ x ∉ T)).card =
    if x=0 ∧ (0 : Fin (m+1)) ∉ T then 1 else 0 := by
  by_cases hx : x=0
  · subst x; by_cases h0 : (0 : Fin (m+1)) ∈ T <;> simp [h0, Finset.filter_and, Finset.filter_eq']
  · simp [hx]

private lemma reindex_card2 (m : ℕ) (T : Finset (Fin (m+1))) (x : Fin (m+1)) :
  (Finset.univ.filter (fun y : Fin (m+1) => (x=0 ∧ y=0) ∧ y ∉ T)).card =
    if x=0 ∧ (0 : Fin (m+1)) ∉ T then 1 else 0 := by
  by_cases hx : x=0
  · subst x; by_cases h0 : (0 : Fin (m+1)) ∈ T <;> simp [h0, Finset.filter_and, Finset.filter_eq']
  · simp [hx]

end PEqualNP.Outside.L_lib_24582

theorem PEqualNP.Outside.L_lib_24582 : (∀ (m : ℕ) (T : Finset (Fin (m + 1))),
  let A : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3 × Fin 3 × Fin (m + 1) → Bool := fun x y =>
    decide ((x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1) ∨
      (x = (0, 0, 0) ∧ y = (0, 1, 0)) ∨ (x = (0, 1, 0) ∧ y = (0, 0, 0)));
  let f : (Fin 3 × Fin 3 × Fin (m + 1) → Fin 3) → ℕ := fun d =>
    (Finset.univ.filter (fun e : (Fin 3 × Fin 3 × Fin (m + 1)) × (Fin 3 × Fin 3 × Fin (m + 1)) =>
      A e.1 e.2 = true ∧ d e.1 = d e.2)).card;
  f (fun x => if x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2 ∈ T then 1 else x.1) =
    4 * (m + 1) * T.card + (if (0 : Fin (m + 1)) ∈ T then 0 else 2)) := by
  classical
  intro m T
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  have htwo (x : Fin (m+1)) : (if x ∈ T then (1 : Fin 3) else 0) ≠ 2 := by
    split_ifs <;> decide
  simp [htwo, Ne.symm (htwo _), PEqualNP.Outside.L_lib_24582.reindex_card1, PEqualNP.Outside.L_lib_24582.reindex_card2]
  by_cases h0 : (0 : Fin (m+1)) ∈ T
  · simp [h0, Finset.sum_add_distrib]
    ring
  · simp [h0, Finset.sum_add_distrib, Finset.filter_eq']
    ring

