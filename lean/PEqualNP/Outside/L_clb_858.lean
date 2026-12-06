import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_858_aux

open Finset

def ipSign (n : ℕ) (x y : Fin n → Bool) : ℤ :=
  (-1) ^ (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card

theorem ipSign_eq_prod (n : ℕ) (x y : Fin n → Bool) :
    ipSign n x y = ∏ i : Fin n, (if x i = true ∧ y i = true then (-1 : ℤ) else 1) := by
  unfold ipSign
  rw [Finset.prod_ite]
  simp

theorem ipSign_orth (n : ℕ) (y y' : Fin n → Bool) :
    ∑ x : Fin n → Bool, ipSign n x y * ipSign n x y' = if y = y' then (2 : ℤ) ^ n else 0 := by
  have h1 : ∀ x : Fin n → Bool, ipSign n x y * ipSign n x y' =
      ∏ i : Fin n, ((if x i = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if x i = true ∧ y' i = true then (-1 : ℤ) else 1)) := by
    intro x
    rw [ipSign_eq_prod, ipSign_eq_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun (i : Fin n) (b : Bool) => (if b = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if b = true ∧ y' i = true then (-1 : ℤ) else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ i : Fin n, (∑ b : Bool, (if b = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if b = true ∧ y' i = true then (-1 : ℤ) else 1)) = if y i = y' i then 2 else 0 := by
    intro i
    cases y i <;> cases y' i <;> simp
  simp_rw [h3]
  rw [Finset.prod_ite_zero]
  by_cases h : y = y'
  · subst h; simp
  · have : ¬ ∀ i ∈ (univ : Finset (Fin n)), y i = y' i :=
      fun hh => h (funext fun i => hh i (mem_univ i))
    rw [if_neg this, if_neg h]

theorem lindsey (n : ℕ) (A B : Finset (Fin n → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2 ≤ (A.card : ℤ) * (B.card : ℤ) * 2 ^ n := by
  have h1 : (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2 ≤
      (A.card : ℤ) * ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 ≤
      ∑ x : Fin n → Bool, (∑ y ∈ B, ipSign n x y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)
  have h3 : ∑ x : Fin n → Bool, (∑ y ∈ B, ipSign n x y) ^ 2 = (B.card : ℤ) * 2 ^ n := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ y ∈ B, ∑ x : Fin n → Bool, ∑ y' ∈ B, ipSign n x y * ipSign n x y' = 2 ^ n := by
      intro y hy
      rw [Finset.sum_comm]
      simp_rw [ipSign_orth]
      simp [hy]
    rw [Finset.sum_congr rfl this]
    simp
  calc (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2
      ≤ (A.card : ℤ) * ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 := h1
    _ ≤ (A.card : ℤ) * ((B.card : ℤ) * 2 ^ n) := by
        apply mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
    _ = (A.card : ℤ) * (B.card : ℤ) * 2 ^ n := by ring

end PEqualNP.Outside.L_clb_858_aux

theorem PEqualNP.Outside.L_clb_858 : (
  ∀ (n V : ℕ) (a : (Fin n → Bool) → Fin V) (g : Fin V → (Fin n → Bool) → Bool),
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (if g (a x) y = true then (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card else 0)) ^ 2 ≤ (V : ℤ) * 2 ^ (3 * n)
  ) := by
  intro n V a g
  classical
  let A : Fin V → Finset (Fin n → Bool) := fun v => Finset.univ.filter (fun x => a x = v)
  let B : Fin V → Finset (Fin n → Bool) := fun v => Finset.univ.filter (fun y => g v y = true)
  have hS : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (if g (a x) y = true then (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card else 0))
      = ∑ v : Fin V, ∑ x ∈ A v, ∑ y ∈ B v, PEqualNP.Outside.L_clb_858_aux.ipSign n x y := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := a)]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun x hx => ?_))
    have hxv : a x = v := (Finset.mem_filter.mp hx).2
    simp only [B, Finset.sum_filter, PEqualNP.Outside.L_clb_858_aux.ipSign, hxv]
  rw [hS]
  have hA : ∑ v : Fin V, ((A v).card : ℤ) = 2 ^ n := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n → Bool)))
      (t := (Finset.univ : Finset (Fin V))) (f := a) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Fintype.card_fin] at this
    have h2 : ((2 ^ n : ℕ) : ℤ) = ∑ v : Fin V, ((A v).card : ℤ) := by
      rw [this]; push_cast; rfl
    rw [← h2]; push_cast; ring
  have hB : ∀ v, ((B v).card : ℤ) ≤ 2 ^ n := by
    intro v
    have : (B v).card ≤ 2 ^ n := by
      have := Finset.card_le_univ (B v)
      simpa [Fintype.card_pi] using this
    exact_mod_cast this
  calc (∑ v : Fin V, ∑ x ∈ A v, ∑ y ∈ B v, PEqualNP.Outside.L_clb_858_aux.ipSign n x y) ^ 2
      ≤ (Finset.univ : Finset (Fin V)).card * ∑ v : Fin V, (∑ x ∈ A v, ∑ y ∈ B v, PEqualNP.Outside.L_clb_858_aux.ipSign n x y) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (V : ℤ) * ∑ v : Fin V, ((A v).card : ℤ) * (2 ^ n * 2 ^ n) := by
        rw [Finset.card_univ, Fintype.card_fin]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro v _
        calc (∑ x ∈ A v, ∑ y ∈ B v, PEqualNP.Outside.L_clb_858_aux.ipSign n x y) ^ 2 ≤ ((A v).card : ℤ) * ((B v).card : ℤ) * 2 ^ n :=
              PEqualNP.Outside.L_clb_858_aux.lindsey n (A v) (B v)
          _ ≤ ((A v).card : ℤ) * (2 ^ n) * 2 ^ n := by gcongr; exact hB v
          _ = ((A v).card : ℤ) * (2 ^ n * 2 ^ n) := by ring
    _ = (V : ℤ) * 2 ^ (3 * n) := by
        rw [← Finset.sum_mul, hA]; ring
