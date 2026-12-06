import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27910_aux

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

theorem adjacent_colors {E : List (ℕ × ℕ)} {col : ℕ → Fin 3}
    (proper : ∀ e ∈ E, col e.1 ≠ col e.2) {u v : ℕ} (h : edgePresent E u v) :
    col u ≠ col v := by
  simp only [edgePresent, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact proper (u, v) h
  · exact (proper (v, u) h).symm

def cappedLayers {n : ℕ} [NeZero n] (E : List (ℕ × ℕ)) (apex : ℕ) :
    (Fin n → ℕ) → List (Fin n → ℕ) → Bool
  | row, [] => (List.finRange n).all fun i => edgePresent E (row i) apex
  | row, next :: rest =>
    (List.finRange n).all (fun i => edgePresent E (row i) (next (i + 1)) &&
      edgePresent E (next i) (row (i + 1))) && cappedLayers E apex next rest

theorem cappedLayers_zero {n : ℕ} [NeZero n] (E : List (ℕ × ℕ)) (col : ℕ → Fin 3)
    (proper : ∀ e ∈ E, col e.1 ≠ col e.2) (apex : ℕ) (row : Fin n → ℕ)
    (rest : List (Fin n → ℕ)) (h : cappedLayers E apex row rest) : skipSum (col ∘ row) = 0 := by
  induction rest generalizing row with
  | nil =>
    apply top_zero _ (col apex)
    intro i
    exact adjacent_colors proper (List.all_eq_true.mp h i (List.mem_finRange i))
  | cons next rest ih =>
    simp only [cappedLayers, Bool.and_eq_true_iff, List.all_eq_true] at h
    have he := fun i => h.1 i (List.mem_finRange i)
    have same : skipSum (col ∘ row) = skipSum (col ∘ next) :=
      layer_preserves _ _ (fun i => adjacent_colors proper (he i).1)
        (fun i => adjacent_colors proper (he i).2)
    exact same.trans (ih next h.2)

theorem deleted_edge (E : List (ℕ × ℕ)) (col : ℕ → Fin 3)
    (proper : ∀ e ∈ E, col e.1 ≠ col e.2) (k x y apex : ℕ)
    (base : Fin (2 * k + 1) → ℕ) (rest : List (Fin (2 * k + 1) → ℕ))
    (cert : (List.finRange (2 * k + 1)).all (fun i =>
        edgePresent ((x, y) :: E) (base i) (base (i + 1))) &&
      cappedLayers ((x, y) :: E) apex base rest) : col x = col y := by
  by_contra hxy
  have augmented (e : ℕ × ℕ) (he : e ∈ (x, y) :: E) : col e.1 ≠ col e.2 := by
    rcases List.mem_cons.mp he with rfl | he
    · exact hxy
    · exact proper e he
  obtain ⟨baseEdges, layers⟩ := Bool.and_eq_true_iff.mp cert
  apply odd_base k (col ∘ base) (fun i =>
    adjacent_colors augmented (List.all_eq_true.mp baseEdges i (List.mem_finRange i)))
  exact cappedLayers_zero _ col augmented apex base rest layers

end PEqualNP.Outside.L_lib_27910_aux

theorem PEqualNP.Outside.L_lib_27910 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 57), (0, 66), (0, 73), (0, 75), (1, 7), (1, 24), (1, 41), (1, 55), (2, 27), (2, 43), (2, 44), (2, 54), (3, 11), (3, 46), (3, 53), (3, 60), (4, 8), (4, 30), (4, 62), (4, 70), (5, 10), (5, 14), (5, 26), (6, 7), (6, 19), (6, 45), (6, 61), (7, 29), (7, 72), (8, 18), (8, 32), (8, 39), (9, 10), (9, 26), (9, 71), (10, 38), (10, 66), (11, 23), (11, 52), (11, 63), (12, 17), (12, 36), (12, 38), (12, 64), (13, 16), (13, 19), (13, 40), (13, 45), (14, 21), (14, 38), (14, 64), (15, 25), (15, 31), (15, 69), (16, 25), (16, 46), (16, 60), (17, 22), (17, 37), (17, 56), (18, 28), (18, 57), (18, 75), (19, 29), (19, 60), (20, 23), (20, 27), (20, 51), (20, 54), (21, 26), (21, 59), (22, 38), (22, 66), (22, 73), (23, 53), (23, 74), (24, 29), (24, 36), (24, 48), (25, 40), (25, 42), (26, 33), (26, 35), (26, 37), (26, 49), (26, 56), (26, 62), (26, 65), (26, 70), (27, 55), (27, 74), (28, 33), (28, 35), (28, 39), (29, 63), (30, 39), (30, 52), (30, 58), (30, 63), (30, 64), (31, 34), (31, 40), (31, 47), (32, 49), (32, 57), (32, 70), (33, 59), (34, 68), (34, 69), (35, 75), (36, 37), (36, 62), (39, 59), (40, 67), (41, 44), (41, 47), (41, 48), (42, 46), (42, 69), (43, 68), (43, 69), (44, 55), (44, 68), (45, 58), (45, 67), (46, 50), (47, 67), (47, 68), (48, 58), (48, 67), (49, 71), (50, 53), (50, 69), (51, 53), (51, 69), (52, 61), (52, 74), (54, 69), (55, 72), (56, 73), (57, 71), (58, 61), (59, 64), (60, 63), (61, 72), (65, 73), (65, 75), (66, 71), (72, 74)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, proper⟩
  have sevenCycle := PEqualNP.Outside.L_lib_27910_aux.deleted_edge _ col proper 3 30 24 69
    ![6, 7, 29, 24, 30, 58, 61]
    [![72, 19, 1, 63, 48, 52, 45],
     ![13, 55, 60, 41, 11, 67, 74],
     ![27, 16, 44, 3, 47, 23, 40],
     ![25, 2, 46, 68, 53, 31, 20],
     ![54, 42, 43, 50, 34, 51, 15]] (by decide +kernel)
  have elevenCycle := PEqualNP.Outside.L_lib_27910_aux.deleted_edge _ col proper 5 30 36 26
    ![0, 57, 18, 8, 39, 30, 64, 12, 38, 22, 66]
    [![71, 75, 32, 28, 4, 59, 36, 14, 17, 10, 73],
     ![65, 49, 35, 70, 33, 62, 21, 37, 5, 56, 9]] (by decide +kernel)
  exact proper (24, 36) (by decide) (sevenCycle.symm.trans elevenCycle)
