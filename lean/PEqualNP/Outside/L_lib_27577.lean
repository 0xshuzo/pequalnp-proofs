import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27577_aux

open scoped BigOperators

private def bit (a b : Fin 3) : ℤ := if (b.val + 3 - a.val) % 3 = 1 then 1 else 0
private def step (a b : Fin 3) : ℤ := 2 * bit a b - 1

private theorem turn_cancel : ∀ a b : Fin 3, a ≠ b → step a b + step b a = 0 := by
  decide +kernel

private theorem turn_invariant : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    step a b + step b c = step a d + step d c := by decide +kernel

private theorem rotate_sum {c : ℕ} [NeZero c] (f : Fin c → ℤ) :
    (∑ j : Fin c, f (j + 1)) = ∑ j : Fin c, f j := by
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin c)) f

private def line {c : ℕ} [NeZero c] (A B : Fin c → Fin 3) : ℤ :=
  ∑ j : Fin c, step (A j) (B (j + 1))

private def zig {c : ℕ} [NeZero c] (A B : Fin c → Fin 3) : ℤ :=
  ∑ j : Fin c, (step (A j) (B (j + 1)) + step (B (j + 1)) (A ((j + 1) + 1)))

private theorem zig_sum {c : ℕ} [NeZero c] (A B : Fin c → Fin 3) :
    zig A B = line A B + line B A := by
  unfold zig line
  rw [Finset.sum_add_distrib, rotate_sum (fun j : Fin c => step (B j) (A (j + 1)))]

private theorem switch {c : ℕ} [NeZero c] (A B D : Fin c → Fin 3)
    (ab : ∀ j, A j ≠ B (j + 1)) (ba : ∀ j, B j ≠ A (j + 1))
    (ad : ∀ j, A j ≠ D (j + 1)) (da : ∀ j, D j ≠ A (j + 1)) :
    line A B + line B A = line A D + line D A := by
  rw [← zig_sum A B, ← zig_sum A D]
  apply Finset.sum_congr rfl
  intro j _
  exact turn_invariant _ _ _ _ (ab j) (ba (j + 1)) (ad j) (da (j + 1))

private theorem star {c : ℕ} [NeZero c] (A : Fin c → Fin 3) (z : Fin 3)
    (hz : ∀ j, A j ≠ z) :
    line A (fun _ => z) + line (fun _ => z) A = 0 := by
  unfold line
  rw [rotate_sum (fun j : Fin c => step z (A j)), ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun j _ => turn_cancel _ _ (hz j))

private theorem winding {c : ℕ} [NeZero c] (hodd : Odd c) (r : ℕ)
    (A : ℕ → Fin c → Fin 3) (z : Fin 3)
    (base : ∀ j, A 0 j ≠ A 0 (j + 1))
    (up : ∀ i ≤ r, ∀ j, A i j ≠ A (i + 1) (j + 1))
    (down : ∀ i ≤ r, ∀ j, A (i + 1) j ≠ A i (j + 1))
    (top : ∀ j, A (r + 1) j ≠ z) : False := by
  let W (i : ℕ) := line (A i) (A (i + 1)) + line (A (i + 1)) (A i)
  have moves (i : ℕ) (hi : i < r) : W i = W (i + 1) :=
    (add_comm _ _).trans (switch (A (i + 1)) (A i) (A (i + 1 + 1))
      (down i (by omega)) (up i (by omega)) (up (i + 1) (by omega)) (down (i + 1) (by omega)))
  have travels (i : ℕ) (hi : i ≤ r) : W 0 = W i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (moves i (by omega))
  have start : line (A 0) (A 0) + line (A 0) (A 0) = W 0 :=
    switch (A 0) (A 0) (A 1) base base (up 0 (by omega)) (down 0 (by omega))
  have last : W r = 0 :=
    (add_comm _ _).trans ((switch (A (r + 1)) (A r) (fun _ => z) (down r le_rfl)
      (up r le_rfl) top (fun j => (top (j + 1)).symm)).trans (star _ _ top))
  have zero_line : line (A 0) (A 0) = 0 := by
    have h := start.trans ((travels r le_rfl).trans last)
    omega
  have parity : line (A 0) (A 0) =
      2 * (∑ j : Fin c, bit (A 0 j) (A 0 (j + 1))) - (c : ℤ) := by
    simp [line, step, Finset.sum_sub_distrib, Finset.mul_sum]
  obtain ⟨k, hk⟩ := hodd
  have hk' : (c : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  omega

private def edges : List (ℕ × ℕ) := [(0, 1), (0, 6), (0, 25), (1, 15), (1, 24), (1, 39), (2, 19), (2, 30), (2, 44), (2, 47), (3, 11), (3, 14), (3, 41), (3, 42), (4, 22), (4, 28), (4, 32), (4, 37), (5, 7), (5, 11), (5, 42), (5, 45), (6, 7), (6, 15), (6, 45), (7, 25), (8, 23), (8, 29), (8, 31), (8, 44), (9, 10), (9, 14), (9, 22), (9, 43), (10, 13), (10, 38), (10, 40), (11, 13), (11, 35), (12, 26), (12, 37), (13, 14), (13, 19), (14, 20), (15, 28), (15, 32), (16, 25), (16, 29), (16, 46), (17, 20), (17, 23), (17, 25), (18, 21), (18, 34), (18, 46), (18, 47), (19, 35), (19, 38), (20, 41), (20, 43), (21, 38), (21, 39), (21, 40), (22, 31), (22, 40), (23, 27), (23, 43), (24, 25), (24, 34), (25, 27), (25, 33), (25, 41), (25, 42), (26, 37), (27, 29), (28, 30), (28, 45), (29, 36), (30, 35), (30, 37), (31, 37), (31, 43), (32, 39), (32, 40), (33, 34), (33, 46), (34, 39), (35, 45), (36, 44), (36, 46), (36, 47), (37, 44), (38, 47)]

private def node (i : ℕ) (j : Fin 9) : ℕ :=
  (([[2, 19, 38, 10, 40, 22, 4, 37, 30], [35, 47, 13, 21, 9, 32, 31, 28, 44], [36, 11, 18, 14, 39, 43, 15, 8, 45], [5, 46, 3, 34, 20, 1, 23, 6, 29], [16, 42, 33, 41, 24, 17, 0, 27, 7]] : List (List ℕ)).getD i []).getD j.val 0

private def edge (x y : ℕ) : Prop := (x, y) ∈ edges ∨ (y, x) ∈ edges

private theorem base_ok : ∀ j : Fin 9, edge (node 0 j) (node 0 (j + 1)) := by
  unfold edge
  decide +kernel

private theorem cross_ok : ∀ (i : Fin 4) (j : Fin 9),
    edge (node i.val j) (node (i.val + 1) (j + 1)) ∧
    edge (node (i.val + 1) j) (node i.val (j + 1)) := by
  unfold edge
  decide +kernel

private theorem top_ok : ∀ j : Fin 9, edge (node 4 j) 25 := by
  unfold edge
  decide +kernel

end PEqualNP.Outside.L_lib_27577_aux

open PEqualNP.Outside.L_lib_27577_aux in
theorem PEqualNP.Outside.L_lib_27577 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 6), (0, 25), (1, 15), (1, 24), (1, 39), (2, 19), (2, 30), (2, 44), (2, 47), (3, 11), (3, 14), (3, 41), (3, 42), (4, 22), (4, 28), (4, 32), (4, 37), (5, 7), (5, 11), (5, 42), (5, 45), (6, 7), (6, 15), (6, 45), (7, 25), (8, 23), (8, 29), (8, 31), (8, 44), (9, 10), (9, 14), (9, 22), (9, 43), (10, 13), (10, 38), (10, 40), (11, 13), (11, 35), (12, 26), (12, 37), (13, 14), (13, 19), (14, 20), (15, 28), (15, 32), (16, 25), (16, 29), (16, 46), (17, 20), (17, 23), (17, 25), (18, 21), (18, 34), (18, 46), (18, 47), (19, 35), (19, 38), (20, 41), (20, 43), (21, 38), (21, 39), (21, 40), (22, 31), (22, 40), (23, 27), (23, 43), (24, 25), (24, 34), (25, 27), (25, 33), (25, 41), (25, 42), (26, 37), (27, 29), (28, 30), (28, 45), (29, 36), (30, 35), (30, 37), (31, 37), (31, 43), (32, 39), (32, 40), (33, 34), (33, 46), (34, 39), (35, 45), (36, 44), (36, 46), (36, 47), (37, 44), (38, 47)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst E
  rintro ⟨col, h⟩
  have diff {x y : ℕ} (he : edge x y) : col x ≠ col y := by
    rcases he with he | he
    · exact h (x, y) he
    · exact (h (y, x) he).symm
  refine winding (c := 9) (by decide) 3 (fun i j => col (node i j)) (col 25)
    (fun j => diff (base_ok j)) ?_ ?_ (fun j => diff (top_ok j))
  · intro i hi j
    exact diff (cross_ok ⟨i, by omega⟩ j).1
  · intro i hi j
    exact diff (cross_ok ⟨i, by omega⟩ j).2
