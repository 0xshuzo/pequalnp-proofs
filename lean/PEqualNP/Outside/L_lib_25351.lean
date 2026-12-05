import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25351 :
  ∀ (nb : ℕ) (E : List (ℕ × ℕ)) (c x : ℕ → ZMod 3),
    (∀ j : ℕ, j < E.length → (E.getD j (0, 0)).1 < nb ∧ (E.getD j (0, 0)).2 < nb) →
    (∀ v : ℕ, v < nb → (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).2 = v then x j else 0) - (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).1 = v then x j else 0) = c v) →
    ∑ v ∈ Finset.range nb, c v = 0 := by
  intro nb E c x hE hc
  have hsum : ∑ v ∈ Finset.range nb, c v = ∑ v ∈ Finset.range nb,
      ((∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).2 = v then x j else 0) -
       (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).1 = v then x j else 0)) :=
    Finset.sum_congr rfl (fun v hv => (hc v (Finset.mem_range.mp hv)).symm)
  have A : ∑ v ∈ Finset.range nb, (∑ j ∈ Finset.range E.length,
      if (E.getD j (0, 0)).2 = v then x j else 0) = ∑ j ∈ Finset.range E.length, x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (hE j (Finset.mem_range.mp hj)).2)]
  have B : ∑ v ∈ Finset.range nb, (∑ j ∈ Finset.range E.length,
      if (E.getD j (0, 0)).1 = v then x j else 0) = ∑ j ∈ Finset.range E.length, x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (hE j (Finset.mem_range.mp hj)).1)]
  rw [hsum, Finset.sum_sub_distrib, A, B, sub_self]
