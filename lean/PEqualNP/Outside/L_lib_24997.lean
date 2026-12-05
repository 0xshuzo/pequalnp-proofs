import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24997_aux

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

theorem pidx_eq (a b u v : ℕ) (hab : a < b) (huv : u ≠ v) :
    pairIdx u v = pairIdx a b ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  constructor
  · intro h
    rcases Nat.lt_or_gt_of_ne huv with h1 | h1
    · simp only [pairIdx, min_eq_left h1.le, max_eq_right h1.le, min_eq_left hab.le,
        max_eq_right hab.le] at h
      exact Or.inl (pair_inj u v a b h1 hab h)
    · simp only [pairIdx, min_eq_right h1.le, max_eq_left h1.le, min_eq_left hab.le,
        max_eq_right hab.le] at h
      have := pair_inj v u a b h1 hab h
      exact Or.inr ⟨this.2, this.1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]
    · rw [h1, h2]
      simp only [pairIdx, min_comm b a, max_comm b a]

theorem main :
  ∀ (m a b u v : ℕ), a < b →
    PEqualNP.UniformTemplate.adj (m ||| 2 ^ PEqualNP.UniformTemplate.pairIdx a b) u v =
      (PEqualNP.UniformTemplate.adj m u v || decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) := by
  intro m a b u v hab
  unfold adj
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases huv : u = v
  · subst huv
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_or]
    symm
    rw [decide_eq_false_iff_not]
    omega
  · have hne : (u != v) = true := by simpa using huv
    rw [hne, Bool.true_and, Bool.true_and]
    congr 1
    rw [decide_eq_decide]
    exact eq_comm.trans (pidx_eq a b u v hab huv)

end PEqualNP.Outside.L_lib_24997_aux

theorem PEqualNP.Outside.L_lib_24997 :
  ∀ (m a b u v : ℕ), a < b →
    PEqualNP.UniformTemplate.adj (m ||| 2 ^ PEqualNP.UniformTemplate.pairIdx a b) u v =
      (PEqualNP.UniformTemplate.adj m u v || decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) := by
  exact PEqualNP.Outside.L_lib_24997_aux.main
