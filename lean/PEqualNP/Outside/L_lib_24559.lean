
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24559 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    ∃ s : Fin n → Fin n → ℤ,
      (∀ x y, s y x = - s x y) ∧
      (∀ x y, adj x y = true → (s x y = 1 ∨ s x y = -1)) ∧
      (∀ q : Fin 4 → Fin n, (∀ j, adj (q j) (q (j + 1)) = true) →
        (∑ j, s (q j) (q (j + 1))) = 0) ∧
      (∀ q : Fin 3 → Fin n, (∀ j, adj (q j) (q (j + 1)) = true) →
        ((∑ j, s (q j) (q (j + 1))) = 3 ∨ (∑ j, s (q j) (q (j + 1))) = -3))
  ) := by
  intro n adj ⟨c, hc⟩
  let f : Fin 3 → Fin 3 → ℤ := fun a b =>
    if b = a + 1 then 1 else if a = b + 1 then -1 else 0
  have hanti : ∀ a b : Fin 3, f b a = - f a b := by decide
  have hedge : ∀ a b : Fin 3, a ≠ b → (f a b = 1 ∨ f a b = -1) := by decide
  have hfour : ∀ a b d e : Fin 3, a ≠ b → b ≠ d → d ≠ e → e ≠ a →
      f a b + f b d + f d e + f e a = 0 := by decide
  have hthree : ∀ a b d : Fin 3, a ≠ b → b ≠ d → d ≠ a →
      (f a b + f b d + f d a = 3 ∨ f a b + f b d + f d a = -3) := by decide
  refine ⟨fun x y => f (c x) (c y), ?_, ?_, ?_, ?_⟩
  · intro x y
    exact hanti (c x) (c y)
  · intro x y h
    exact hedge _ _ (hc x y h)
  · intro q hq
    have h0 := hc _ _ (hq 0)
    have h1 := hc _ _ (hq 1)
    have h2 := hc _ _ (hq 2)
    have h3 := hc _ _ (hq 3)
    rw [Fin.sum_univ_four]
    exact hfour _ _ _ _ h0 h1 h2 h3
  · intro q hq
    have h0 := hc _ _ (hq 0)
    have h1 := hc _ _ (hq 1)
    have h2 := hc _ _ (hq 2)
    rw [Fin.sum_univ_three]
    exact hthree _ _ _ h0 h1 h2
