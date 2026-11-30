import PEqualNP.Defs

namespace PEqualNP.Outside.OrderedRepeat
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V]

/-- A nonnegative recurrence with strictly earlier dependencies preserves the
sign of its constant input at every coordinate. -/
theorem recurrence (T : V → V → ℚ) (ord : V → Nat)
    (pos : ∀ i j, 0 ≤ T i j) (prior : ∀ i j, T i j ≠ 0 → ord j < ord i)
    (x : V → ℚ) (a : ℚ) (nz : 0 ≤ a) (rec : ∀ i, x i = a + ∑ j, T i j * x j) :
    ∀ i, 0 ≤ x i := by
  have step (n : Nat) : ∀ i, ord i = n → 0 ≤ x i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hn
      rw [rec i]
      apply add_nonneg nz
      apply Finset.sum_nonneg
      intro j _
      by_cases e : T i j = 0
      · simp [e]
      · exact mul_nonneg (pos i j) (ih (ord j) (hn ▸ prior i j e) j rfl)
  exact fun i => step (ord i) i rfl

theorem injectZero (T : V → V → ℚ) (ord : V → Nat) (w x : V → ℚ) (a : ℚ)
    (pos : ∀ i j, 0 ≤ T i j) (prior : ∀ i j, T i j ≠ 0 → ord j < ord i)
    (weight : ∀ j, 0 ≤ w j)
    (balance : a + ∑ j, w j * x j = 0)
    (rec : ∀ i, x i = a + ∑ j, T i j * x j) : x = 0 := by
  have negrec (i : V) : -x i = -a + ∑ j, T i j * (-x j) := by
    simp only [mul_neg,Finset.sum_neg_distrib]
    linear_combination -(rec i)
  have ha : a=0 := by
    by_cases le : 0 ≤ a
    · have p := recurrence T ord pos prior x a le rec
      have sumNonneg : 0 ≤ ∑ j, w j * x j := Finset.sum_nonneg fun j _ => mul_nonneg (weight j) (p j)
      linarith
    · have p := recurrence T ord pos prior (fun j => -x j) (-a) (by linarith) negrec
      have sumNonpos : (∑ j, w j * x j) ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (weight j) (by have := p j; linarith)
      linarith
  have p := recurrence T ord pos prior x a (by rw [ha]) rec
  have n := recurrence T ord pos prior (fun j => -x j) (-a) (by simp [ha]) negrec
  funext i
  change x i = 0
  have := p i
  have := n i
  linarith

end PEqualNP.Outside.OrderedRepeat
