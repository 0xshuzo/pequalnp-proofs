import PEqualNP.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

namespace PEqualNP.Outside.L_lib_27785

private def turn (a b : Fin 3) : ℤ :=
  if a = b then 0 else if b = a + 1 then 1 else -1

private theorem twoSteps : ∀ a b c : Fin 3, a ≠ b → b ≠ c →
    turn a b + turn b c = -(turn a c + turn a c) := by decide +kernel

private abbrev rot := finRotate 15
private abbrev Row := Fin 15 → Fin 3

private def across (a b : Row) : ℤ := ∑ i, turn (a i) (b (rot i))
private def winding (a : Row) : ℤ := ∑ i, turn (a i) (a (rot (rot i)))
private def links (a b : Row) := ∀ i, a i ≠ b (rot i)

private theorem count (a b : Row) (ab : links a b) (ba : links b a) :
    across a b + across b a = -(winding a + winding a) := by
  have q := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => twoSteps _ _ _ (ab i) (ba (rot i)))
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at q
  rw [Equiv.sum_comp rot (fun i => turn (b i) (a (rot i)))] at q
  exact q

private theorem transfer (a b : Row) (ab : links a b) (ba : links b a) :
    winding a = winding b := by
  have := count a b ab ba
  have := count b a ba ab
  omega

private theorem oddBase (a : Row) (h : links a a) : winding a ≠ 0 := by
  have parity : ∀ x y : Fin 3, x ≠ y →
      turn x y = 2 * (if y = x + 1 then (0 : ℤ) else -1) + 1 := by decide +kernel
  have q := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => parity _ _ (h i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at q
  change across a a = _ at q
  have := count a a h h
  omega

private def base : Fin 15 → ℕ := ![28,41,12,35,33,38,44,30,9,46,32,31,39,5,47]
private def middle : Fin 15 → ℕ := ![18,21,17,26,14,1,19,45,27,43,23,42,4,10,34]
private def top : Fin 15 → ℕ := ![0,25,24,13,20,6,40,3,29,16,11,22,37,15,2]
private def apex : Fin 15 → ℕ := fun _ => 36

end PEqualNP.Outside.L_lib_27785

open PEqualNP.Outside.L_lib_27785 in

theorem PEqualNP.Outside.L_lib_27785 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 21), (0, 23), (0, 34), (0, 36), (1, 20), (1, 33), (1, 40), (1, 44), (2, 10), (2, 18), (2, 36), (3, 17), (3, 19), (3, 27), (3, 36), (4, 5), (4, 15), (4, 22), (4, 31), (4, 35), (5, 34), (5, 39), (5, 47), (6, 14), (6, 19), (6, 36), (7, 9), (7, 13), (7, 20), (8, 12), (8, 37), (9, 30), (9, 43), (9, 45), (9, 46), (10, 29), (10, 37), (10, 39), (10, 47), (11, 36), (11, 42), (11, 43), (12, 21), (12, 26), (12, 35), (12, 41), (12, 42), (13, 14), (13, 17), (13, 36), (14, 25), (14, 35), (14, 38), (15, 34), (15, 36), (16, 21), (16, 23), (16, 27), (16, 36), (17, 25), (17, 35), (17, 41), (18, 25), (18, 41), (18, 47), (19, 30), (19, 38), (20, 26), (20, 36), (21, 24), (21, 28), (22, 23), (22, 36), (23, 31), (23, 46), (24, 26), (24, 36), (25, 36), (26, 33), (27, 30), (27, 46), (28, 34), (28, 41), (28, 47), (29, 36), (29, 43), (29, 45), (30, 44), (31, 32), (31, 39), (32, 42), (32, 43), (32, 46), (33, 35), (33, 38), (36, 37), (36, 40), (37, 42), (37, 43), (38, 44), (39, 42), (40, 45), (44, 45)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE ⟨col, h⟩
  have rowLink (a b : Fin 15 → ℕ)
      (adj : ∀ i, (a i, b (rot i)) ∈ E ∨ (b (rot i), a i) ∈ E) :
      links (col ∘ a) (col ∘ b) := by
    intro i
    rcases adj i with e | e
    · exact h _ e
    · exact (h _ e).symm
  have shift (a b : Fin 15 → ℕ) := transfer (col ∘ a) (col ∘ b)
  apply oddBase (col ∘ base) (rowLink _ _ (by subst E; decide +kernel))
  rw [shift base middle, shift middle top, shift top apex]
  · simp [winding, apex, turn]
  all_goals apply rowLink; subst E; decide +kernel
