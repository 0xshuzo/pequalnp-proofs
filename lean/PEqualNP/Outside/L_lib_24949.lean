import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24949_aux

def rot {n : ℕ} (v : Fin n) (j : Fin 3) : (Fin n → Fin 3) ≃ (Fin n → Fin 3) where
  toFun c := Function.update c v (c v + j)
  invFun c := Function.update c v (c v - j)
  left_inv c := by
    funext u
    by_cases h : u = v
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv c := by
    funext u
    by_cases h : u = v
    · subst h; simp
    · simp [Function.update_of_ne h]

theorem count3 (p : Prop) [Decidable p] (a b : Fin 3) :
    (∑ k : Fin 3, if p ∧ k ≠ a ∧ k ≠ b then (1 : ℕ) else 0) =
      (if p then 1 else 0) + (if p ∧ a = b then 1 else 0) := by
  by_cases hp : p
  · simp only [hp, true_and, ite_true]
    rw [Fin.sum_univ_three]
    revert a b
    decide
  · simp [hp]

end PEqualNP.Outside.L_lib_24949_aux

open PEqualNP.Outside.L_lib_24949_aux in
theorem PEqualNP.Outside.L_lib_24949 :
    (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (v x y : Fin n),
  (∀ u w, adj u w = adj w u) → (∀ u, adj u u = false) → x ≠ y →
  (∀ w, adj v w = true ↔ (w = x ∨ w = y)) →
  3 * (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u w, adj u w = true → c u ≠ c w).card =
  (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u w, u ≠ v → w ≠ v → adj u w = true → c u ≠ c w).card +
  (Finset.univ.filter fun c : Fin n → Fin 3 =>
      (∀ u w, u ≠ v → w ≠ v → adj u w = true → c u ≠ c w) ∧ c x = c y).card) := by
  intro n adj v x y hsym hirr hxy hv
  have hxv : x ≠ v := by
    intro h
    have := (hv x).2 (Or.inl rfl)
    rw [h, hirr] at this
    exact Bool.false_ne_true this
  have hyv : y ≠ v := by
    intro h
    have := (hv y).2 (Or.inr rfl)
    rw [h, hirr] at this
    exact Bool.false_ne_true this
  have key : ∀ (c : Fin n → Fin 3) (k : Fin 3),
      (∀ u w, adj u w = true → Function.update c v k u ≠ Function.update c v k w) ↔
        ((∀ u w, u ≠ v → w ≠ v → adj u w = true → c u ≠ c w) ∧ k ≠ c x ∧ k ≠ c y) := by
    intro c k
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro u w hu hw huw
        have := h u w huw
        rwa [Function.update_of_ne hu, Function.update_of_ne hw] at this
      · have := h v x ((hv x).2 (Or.inl rfl))
        rwa [Function.update_self, Function.update_of_ne hxv] at this
      · have := h v y ((hv y).2 (Or.inr rfl))
        rwa [Function.update_self, Function.update_of_ne hyv] at this
    · rintro ⟨hP, hkx, hky⟩ u w huw
      by_cases hu : u = v
      · subst hu
        have hw : w ≠ u := by
          intro e; subst e; rw [hirr] at huw; exact Bool.false_ne_true huw
        rw [Function.update_self, Function.update_of_ne hw]
        rcases (hv w).1 huw with e | e <;> subst e
        · exact hkx
        · exact hky
      · by_cases hw : w = v
        · subst hw
          rw [Function.update_self, Function.update_of_ne hu]
          rw [hsym] at huw
          rcases (hv u).1 huw with e | e <;> subst e
          · exact fun h => hkx h.symm
          · exact fun h => hky h.symm
        · rw [Function.update_of_ne hu, Function.update_of_ne hw]
          exact hP u w hu hw huw
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  calc 3 * (∑ c : Fin n → Fin 3, if (∀ u w, adj u w = true → c u ≠ c w) then 1 else 0)
      = ∑ j : Fin 3, ∑ c : Fin n → Fin 3, (if (∀ u w, adj u w = true → c u ≠ c w) then 1 else 0) := by
        simp
    _ = ∑ j : Fin 3, ∑ c : Fin n → Fin 3,
          (if (∀ u w, adj u w = true → rot v j c u ≠ rot v j c w) then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Equiv.sum_comp (rot v j)
          (fun c => if (∀ u w, adj u w = true → c u ≠ c w) then 1 else 0)).symm
    _ = ∑ c : Fin n → Fin 3, ∑ j : Fin 3,
          (if (∀ u w, adj u w = true → rot v j c u ≠ rot v j c w) then 1 else 0) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have e1 : (∑ j : Fin 3,
            (if (∀ u w, adj u w = true → rot v j c u ≠ rot v j c w) then (1 : ℕ) else 0)) =
            ∑ k : Fin 3, (if (∀ u w, adj u w = true →
              Function.update c v k u ≠ Function.update c v k w) then 1 else 0) :=
          Equiv.sum_comp (Equiv.addLeft (c v)) (fun k => if (∀ u w, adj u w = true →
              Function.update c v k u ≠ Function.update c v k w) then 1 else 0)
        rw [e1]
        simp only [key]
        exact count3 _ _ _
