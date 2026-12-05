import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25026_aux

lemma cons_iff (n : ℕ) (a : Fin 3) (t : Fin (n + 1) → Fin 3) :
    (∀ u v : Fin (n + 1 + 1), u.val + 1 = v.val →
        (Fin.cons a t : Fin (n + 1 + 1) → Fin 3) u ≠ (Fin.cons a t : Fin (n + 1 + 1) → Fin 3) v) ↔
      (a ≠ t 0 ∧ ∀ u v : Fin (n + 1), u.val + 1 = v.val → t u ≠ t v) := by
  constructor
  · intro h
    refine ⟨?_, fun u v huv => ?_⟩
    · have := h 0 (Fin.succ 0) (by simp)
      simpa only [Fin.cons_zero, Fin.cons_succ] using this
    · have := h u.succ v.succ (by simp [huv])
      simpa only [Fin.cons_succ] using this
  · rintro ⟨h0, h⟩ u v huv
    induction u using Fin.cases with
    | zero =>
      induction v using Fin.cases with
      | zero => simp at huv
      | succ v =>
        have hv : v = 0 := by ext; simp at huv; omega
        subst hv
        simpa only [Fin.cons_zero, Fin.cons_succ] using h0
    | succ u =>
      induction v using Fin.cases with
      | zero => simp at huv
      | succ v =>
        simp only [Fin.cons_succ]
        exact h u v (by simp at huv; omega)

lemma step (n : ℕ) :
    (Finset.univ.filter fun c : Fin (n + 1 + 1) → Fin 3 =>
        ∀ u v : Fin (n + 1 + 1), u.val + 1 = v.val → c u ≠ c v).card =
      2 * (Finset.univ.filter fun c : Fin (n + 1) → Fin 3 =>
        ∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v).card := by
  have himg : (Finset.univ.filter fun c : Fin (n + 1 + 1) → Fin 3 =>
        ∀ u v : Fin (n + 1 + 1), u.val + 1 = v.val → c u ≠ c v) =
      ((Finset.univ : Finset (Fin 3 × (Fin (n + 1) → Fin 3))).filter fun p =>
          p.1 ≠ p.2 0 ∧ p.2 ∈ (Finset.univ.filter fun c : Fin (n + 1) → Fin 3 =>
            ∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v)).image
        (fun p => (Fin.cons p.1 p.2 : Fin (n + 1 + 1) → Fin 3)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
    constructor
    · intro hc
      refine ⟨c 0, Fin.tail c, ?_, Fin.cons_self_tail c⟩
      rw [← cons_iff n (c 0) (Fin.tail c), Fin.cons_self_tail]
      exact hc
    · rintro ⟨a, t, ht, rfl⟩
      exact (cons_iff n a t).mpr ht
  rw [himg, Finset.card_image_of_injective]
  · generalize hS : (Finset.univ.filter fun c : Fin (n + 1) → Fin 3 =>
        ∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v) = S
    have key : ∀ t : Fin (n + 1) → Fin 3,
        (∑ a : Fin 3, if a ≠ t 0 ∧ t ∈ S then 1 else 0) = if t ∈ S then 2 else 0 := by
      intro t
      by_cases ht : t ∈ S
      · simp only [ht, and_true, ite_true]
        rw [Fin.sum_univ_three]
        generalize t 0 = x
        fin_cases x <;> decide
      · simp [ht]
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    simp only [key]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p q h
    exact Prod.ext (Fin.cons_inj.mp h).1 (Fin.cons_inj.mp h).2

end PEqualNP.Outside.L_lib_25026_aux

open PEqualNP.Outside.L_lib_25026_aux in
theorem PEqualNP.Outside.L_lib_25026 : (∀ n : ℕ, (Finset.univ.filter fun c : Fin (n + 1) → Fin 3 =>
    ∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v).card = 3 * 2 ^ n) := by
  intro n
  induction n with
  | zero =>
    have h : (Finset.univ.filter fun c : Fin (0 + 1) → Fin 3 =>
        ∀ u v : Fin (0 + 1), u.val + 1 = v.val → c u ≠ c v) = Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro u v huv
      exfalso
      have := u.isLt
      have := v.isLt
      omega
    rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  | succ k ih =>
    rw [step, ih]
    ring
