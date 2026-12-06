import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27460_aux

def turn (x y : Fin 3) : ℤ := if x = y then 0 else if x + 1 = y then 1 else -1

def height (apex x : Fin 3) : ℤ := if x = apex + 1 then 0 else 1

theorem two_edges : ∀ x y z : Fin 3, x ≠ y → y ≠ z →
    turn x y + turn y z = -2 * turn x z := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

theorem avoids_apex : ∀ a x y : Fin 3, x ≠ a → y ≠ a →
    turn x y = height a y - height a x := by
  intro a x y
  fin_cases a <;> fin_cases x <;> fin_cases y <;> decide

section
variable {n : ℕ} [NeZero n]

theorem sum_shift (f : Fin n → ℤ) : (∑ i, f (i + 1)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f

def skipSum (x : Fin n → Fin 3) : ℤ := ∑ i, turn (x i) (x (i + 1 + 1))
def edgeSum (x y : Fin n → Fin 3) : ℤ := ∑ i, turn (x i) (y (i + 1))

theorem zigzag (x y : Fin n → Fin 3)
    (hxy : ∀ i, x i ≠ y (i + 1)) (hyx : ∀ i, y i ≠ x (i + 1)) :
    edgeSum x y + edgeSum y x = -2 * skipSum x := by
  calc
    _ = (∑ i, turn (x i) (y (i + 1))) +
        ∑ i, turn (y (i + 1)) (x (i + 1 + 1)) :=
      congrArg (edgeSum x y + ·) (sum_shift (fun i => turn (y i) (x (i + 1)))).symm
    _ = ∑ i, (turn (x i) (y (i + 1)) + turn (y (i + 1)) (x (i + 1 + 1))) :=
      Finset.sum_add_distrib.symm
    _ = ∑ i, -2 * turn (x i) (x (i + 1 + 1)) :=
      Finset.sum_congr rfl fun i _ => two_edges _ _ _ (hxy i) (hyx (i + 1))
    _ = _ := by rw [skipSum, Finset.mul_sum]

theorem layer_preserves (x y : Fin n → Fin 3)
    (hxy : ∀ i, x i ≠ y (i + 1)) (hyx : ∀ i, y i ≠ x (i + 1)) :
    skipSum x = skipSum y := by
  have hx := zigzag x y hxy hyx
  have hy := zigzag y x hyx hxy
  omega

theorem top_zero (x : Fin n → Fin 3) (a : Fin 3) (ha : ∀ i, x i ≠ a) : skipSum x = 0 := by
  let f (i : Fin n) := height a (x i)
  have hsum : (∑ i, f (i + 1 + 1)) = ∑ i, f i :=
    (sum_shift (fun i => f (i + 1))).trans (sum_shift f)
  calc
    skipSum x = ∑ i, (f (i + 1 + 1) - f i) :=
      Finset.sum_congr rfl fun i _ => avoids_apex a _ _ (ha i) (ha (i + 1 + 1))
    _ = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]

end

theorem odd_base (k : ℕ) (x : Fin (2 * k + 1) → Fin 3)
    (hx : ∀ i, x i ≠ x (i + 1)) : skipSum x ≠ 0 := by
  let pos (i : Fin (2 * k + 1)) : ℤ := if x i + 1 = x (i + 1) then 1 else 0
  have he (i) : turn (x i) (x (i + 1)) = 2 * pos i - 1 := by
    by_cases h : x i + 1 = x (i + 1) <;> simp [turn, pos, hx i, h]
  have hd : edgeSum x x = 2 * (∑ i, pos i) - (2 * (k : ℤ) + 1) := by
    calc
      edgeSum x x = ∑ i, (2 * pos i - 1) := Finset.sum_congr rfl fun i _ => he i
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  have hz := zigzag x x hx hx
  intro h
  rw [h, hd] at hz
  omega

def edgePresent (E : List (ℕ × ℕ)) (u v : ℕ) : Bool := E.contains (u, v) || E.contains (v, u)

theorem four_layers (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) (proper : ∀ e ∈ E, col e.1 ≠ col e.2)
    (k : ℕ) (base first second top : Fin (2 * k + 1) → ℕ) (apex : ℕ)
    (cert : ∀ i, edgePresent E (base i) (base (i + 1)) ∧
      (edgePresent E (base i) (first (i + 1)) ∧ edgePresent E (first i) (base (i + 1))) ∧
      (edgePresent E (first i) (second (i + 1)) ∧ edgePresent E (second i) (first (i + 1))) ∧
      (edgePresent E (second i) (top (i + 1)) ∧ edgePresent E (top i) (second (i + 1))) ∧
      edgePresent E (top i) apex) : False := by
  have diff {u v : ℕ} (h : edgePresent E u v) : col u ≠ col v := by
    simp only [edgePresent, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with h | h
    · exact proper (u, v) h
    · exact (proper (v, u) h).symm
  have step (a b : Fin (2 * k + 1) → ℕ)
      (h : ∀ i, edgePresent E (a i) (b (i + 1)) ∧ edgePresent E (b i) (a (i + 1))) :
      skipSum (col ∘ a) = skipSum (col ∘ b) :=
    layer_preserves _ _ (fun i => diff (h i).1) (fun i => diff (h i).2)
  apply odd_base k (col ∘ base) (fun i => diff (cert i).1)
  calc
    skipSum (col ∘ base) = skipSum (col ∘ first) := step _ _ fun i => (cert i).2.1
    _ = skipSum (col ∘ second) := step _ _ fun i => (cert i).2.2.1
    _ = skipSum (col ∘ top) := step _ _ fun i => (cert i).2.2.2.1
    _ = 0 := top_zero _ (col apex) fun i => diff (cert i).2.2.2.2

end PEqualNP.Outside.L_lib_27460_aux

theorem PEqualNP.Outside.L_lib_27460 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 8), (0, 19), (0, 32), (1, 2), (1, 4), (1, 10), (2, 12), (2, 19), (3, 19), (3, 20), (3, 31), (4, 12), (4, 24), (5, 11), (5, 18), (5, 36), (5, 37), (6, 7), (6, 17), (6, 31), (6, 33), (7, 11), (7, 24), (7, 37), (8, 16), (8, 23), (8, 35), (9, 13), (9, 32), (9, 36), (9, 37), (10, 24), (10, 32), (10, 37), (11, 15), (11, 17), (12, 21), (12, 22), (12, 27), (12, 28), (12, 31), (12, 33), (12, 34), (13, 14), (13, 23), (13, 29), (14, 20), (14, 21), (14, 22), (15, 16), (15, 18), (15, 35), (16, 17), (16, 20), (17, 25), (18, 26), (18, 30), (19, 28), (19, 35), (20, 23), (20, 25), (21, 25), (22, 29), (23, 32), (24, 31), (25, 33), (26, 28), (26, 34), (26, 35), (27, 29), (27, 30), (29, 36), (30, 34), (30, 36)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, proper⟩
  exact PEqualNP.Outside.L_lib_27460_aux.four_layers _ col proper 4
    ![5, 11, 15, 16, 8, 23, 32, 9, 37]
    ![7, 18, 17, 35, 20, 0, 13, 10, 36]
    ![30, 6, 26, 25, 19, 14, 1, 29, 24]
    ![31, 34, 33, 28, 21, 2, 22, 4, 27] 12
    (by intro i; fin_cases i <;> decide +kernel)
