import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25352 : (
  ∀ (nb : ℕ) (E : List (ℕ × ℕ)) (c x : ℕ → ZMod 3) (j0 : ℕ) (t : ZMod 3), j0 < E.length →
    (∀ v : ℕ, v < nb → (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).2 = v then x j else 0) - (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).1 = v then x j else 0) = c v) →
    let y : ℕ → ZMod 3 := fun j => if j = j0 then x j + t else x j;
    ∀ v : ℕ, v < nb → (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).2 = v then y j else 0) - (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).1 = v then y j else 0) = c v + (if (E.getD j0 (0, 0)).2 = v then t else 0) - (if (E.getD j0 (0, 0)).1 = v then t else 0)
  ) := by
  intro nb E c x j0 t hj0 hx y v hv
  have key : ∀ f : ℕ → ℕ, (∑ j ∈ Finset.range E.length, if f j = v then y j else 0)
      = (∑ j ∈ Finset.range E.length, if f j = v then x j else 0) + (if f j0 = v then t else 0) := by
    intro f
    have h1 : ∀ j, (if f j = v then y j else 0)
        = (if f j = v then x j else 0) + (if j0 = j then (if f j = v then t else 0) else 0) := by
      intro j
      simp only [y]
      by_cases hj : j = j0
      · subst hj; split_ifs <;> simp
      · rw [if_neg hj, if_neg (Ne.symm hj), add_zero]
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr hj0)]
  rw [key (fun j => (E.getD j (0, 0)).2), key (fun j => (E.getD j (0, 0)).1)]
  have := hx v hv
  rw [← this]
  ring
