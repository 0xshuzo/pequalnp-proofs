import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24994_aux

open PEqualNP.UniformTemplate

theorem two_tri (v : ℕ) : 2 * (v * (v - 1) / 2) = v * (v - 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self v)

theorem pair_inj (u v u' v' : ℕ) (h : u < v) (h' : u' < v')
    (he : v * (v - 1) / 2 + u = v' * (v' - 1) / 2 + u') : u = u' ∧ v = v' := by
  have e1 := two_tri v
  have e2 := two_tri v'
  obtain ⟨a, rfl⟩ : ∃ a, v = a + 1 := ⟨v - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v' = b + 1 := ⟨v' - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e1 e2 he
  have key : (a + 1) * a + 2 * u = (b + 1) * b + 2 * u' := by omega
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    nlinarith [Nat.mul_le_mul (show a + 1 ≤ b by omega) (show a + 2 ≤ b + 1 by omega)]
  · subst hab
    omega
  · exfalso
    nlinarith [Nat.mul_le_mul (show b + 1 ≤ a by omega) (show b + 2 ≤ a + 1 by omega)]

theorem main :
  ∀ (u v u' v' : ℕ),
    (u < v → u' < v' → PEqualNP.UniformTemplate.pairIdx u v = PEqualNP.UniformTemplate.pairIdx u' v' → u = u' ∧ v = v') ∧
    PEqualNP.UniformTemplate.pairIdx u v = PEqualNP.UniformTemplate.pairIdx v u := by
  intro u v u' v'
  have hsym : pairIdx u v = pairIdx v u := by simp only [pairIdx, min_comm u v, max_comm u v]
  refine ⟨fun h h' he => ?_, hsym⟩
  simp only [pairIdx, min_eq_left h.le, max_eq_right h.le, min_eq_left h'.le, max_eq_right h'.le] at he
  exact pair_inj u v u' v' h h' he

end PEqualNP.Outside.L_lib_24994_aux

theorem PEqualNP.Outside.L_lib_24994 :
  ∀ (u v u' v' : ℕ),
    (u < v → u' < v' → PEqualNP.UniformTemplate.pairIdx u v = PEqualNP.UniformTemplate.pairIdx u' v' → u = u' ∧ v = v') ∧
    PEqualNP.UniformTemplate.pairIdx u v = PEqualNP.UniformTemplate.pairIdx v u := by
  exact PEqualNP.Outside.L_lib_24994_aux.main
