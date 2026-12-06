import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27656_aux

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

end PEqualNP.Outside.L_lib_27656_aux

theorem PEqualNP.Outside.L_lib_27656 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 17), (0, 21), (0, 23), (0, 44), (1, 3), (1, 6), (1, 8), (1, 15), (2, 3), (2, 34), (2, 51), (3, 7), (3, 10), (3, 12), (3, 14), (3, 20), (3, 22), (3, 23), (3, 24), (3, 26), (3, 37), (3, 44), (4, 29), (4, 31), (4, 36), (4, 49), (5, 6), (5, 8), (5, 12), (5, 22), (6, 20), (6, 41), (7, 17), (7, 43), (8, 10), (8, 38), (9, 15), (9, 16), (9, 18), (9, 50), (9, 53), (10, 52), (11, 30), (11, 39), (11, 42), (11, 54), (12, 40), (12, 41), (13, 30), (13, 33), (13, 39), (13, 45), (14, 21), (14, 45), (14, 52), (15, 28), (15, 29), (15, 36), (16, 28), (16, 30), (16, 33), (16, 40), (17, 34), (17, 37), (17, 50), (18, 29), (18, 32), (18, 40), (19, 28), (19, 36), (19, 48), (20, 51), (21, 37), (21, 47), (22, 38), (23, 47), (24, 33), (24, 41), (25, 28), (25, 33), (25, 48), (26, 38), (26, 47), (27, 29), (27, 31), (27, 36), (27, 48), (29, 46), (30, 53), (31, 39), (31, 54), (32, 46), (32, 48), (33, 34), (33, 51), (34, 44), (35, 45), (35, 46), (35, 48), (38, 52), (39, 49), (40, 48), (40, 53), (41, 51), (42, 48), (42, 50), (42, 53), (43, 45), (43, 48), (45, 49), (46, 49), (47, 52), (48, 54)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, proper⟩
  have nineCycle := PEqualNP.Outside.L_lib_27656_aux.deleted_edge _ col proper 4 33 43 48
    ![15, 9, 16, 30, 13, 39, 49, 4, 29]
    [![18, 28, 53, 33, 11, 45, 31, 46, 36], ![19, 40, 25, 42, 43, 54, 35, 27, 32]] (by decide +kernel)
  have thirteenCycle := PEqualNP.Outside.L_lib_27656_aux.deleted_edge _ col proper 6 33 7 3
    ![5, 8, 38, 52, 47, 21, 0, 17, 34, 33, 51, 41, 6]
    [![1, 22, 10, 26, 14, 23, 37, 44, 7, 2, 24, 20, 12]] (by decide +kernel)
  exact proper (7, 43) (by decide) (thirteenCycle.symm.trans nineCycle)
