import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28003

open scoped BigOperators

private def iz (a : Fin 3) : ℤ := a.val
private def mark (a b : Fin 3) : ℤ := if (iz b - iz a) % 3 = 1 then 0 else 1
private def inc (a b : Fin 3) : ℤ := 1 - 2 * mark a b

private theorem iz_ne {a b : Fin 3} (h : a ≠ b) : iz a ≠ iz b := by
  intro e
  apply h
  apply Fin.ext
  unfold iz at e
  exact_mod_cast e

private theorem inc_mod {a b : Fin 3} (hne : a ≠ b) :
    inc a b % 3 = (iz b - iz a) % 3 := by
  have ha : 0 ≤ iz a ∧ iz a < 3 := by
    unfold iz
    exact ⟨by omega, by exact_mod_cast a.isLt⟩
  have hb : 0 ≤ iz b ∧ iz b < 3 := by
    unfold iz
    exact ⟨by omega, by exact_mod_cast b.isLt⟩
  have h := iz_ne hne
  unfold inc mark
  split <;> omega

private theorem twoPaths {a b c d : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (had : a ≠ d) (hdc : d ≠ c) :
    inc a b + inc b c = inc a d + inc d c := by
  have h1 := inc_mod hab
  have h2 := inc_mod hbc
  have h3 := inc_mod had
  have h4 := inc_mod hdc
  have hmod : (inc a b + inc b c - inc a d - inc d c) % 3 = 0 := by omega
  clear h1 h2 h3 h4
  unfold inc mark at *
  split at hmod <;> split at hmod <;> split at hmod <;> split at hmod <;> omega

variable {n : ℕ} [NeZero n]

private theorem shiftSum (f : Fin n → ℤ) : (∑ i, f (i + 1)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f

private def cross (a b : Fin n → Fin 3) : Prop :=
  ∀ i, a i ≠ b (i + 1) ∧ b i ≠ a (i + 1)

private theorem cross_swap {a b : Fin n → Fin 3} (h : cross a b) : cross b a :=
  fun i => (h i).symm

private def wsum (a b : Fin n → Fin 3) : ℤ :=
  ∑ i, (inc (a i) (b (i + 1)) + inc (b (i + 1)) (a (i + 1 + 1)))

private theorem wsum_swap (a b : Fin n → Fin 3) : wsum a b = wsum b a := by
  unfold wsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [shiftSum (fun i => inc (b i) (a (i + 1))), shiftSum (fun i => inc (a i) (b (i + 1)))]
  exact Int.add_comm _ _

private theorem wsum_move {a b c : Fin n → Fin 3} (hab : cross a b) (hac : cross a c) :
    wsum a b = wsum a c := by
  apply Finset.sum_congr rfl
  intro i _
  exact twoPaths (hab i).1 (hab (i+1)).2 (hac i).1 (hac (i+1)).2

private theorem wsum_apex {a b : Fin n → Fin 3} {p : Fin 3}
    (hab : cross a b) (hap : ∀ i, a i ≠ p) : wsum a b = 0 := by
  rw [wsum_move hab (c := fun _ => p) (fun i => ⟨hap i, (hap (i+1)).symm⟩)]
  unfold wsum
  have hc (u : Fin 3) (hu : u ≠ p) : inc u p + inc p u = 0 := by
    have h1 := inc_mod hu
    have h2 := inc_mod hu.symm
    have hm : (inc u p + inc p u) % 3 = 0 := by omega
    clear h1 h2
    unfold inc mark at *
    split at hm <;> split at hm <;> omega
  rw [Finset.sum_add_distrib]
  rw [shiftSum (fun i => inc p (a (i + 1))), shiftSum (fun i => inc p (a i))]
  rw [← Finset.sum_add_distrib]
  simp only [hc _ (hap _), Finset.sum_const_zero]

private theorem wsum_bottom (a : Fin n → Fin 3) (hn : n % 2 = 1) : wsum a a ≠ 0 := by
  unfold wsum
  rw [Finset.sum_add_distrib, shiftSum (fun i => inc (a i) (a (i + 1)))]
  have hm : (∑ i, inc (a i) (a (i + 1))) = (n : ℤ) - 2 * ∑ i, mark (a i) (a (i + 1)) := by
    simp only [inc, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hm]
  omega

private theorem wsum_zero {rows : ℕ → Fin n → Fin 3} (h : ℕ) (p : Fin 3)
    (hcross : ∀ j < h, cross (rows j) (rows (j+1))) (hap : ∀ i, rows h i ≠ p)
    (hbase : cross (rows 0) (rows 0)) : wsum (rows 0) (rows 0) = 0 := by
  by_cases hh : h = 0
  · subst h
    exact wsum_apex hbase hap
  have path : ∀ j < h, wsum (rows j) (rows (j+1)) = wsum (rows 0) (rows 0) := by
    intro j
    induction j with
    | zero => exact fun hj => wsum_move (hcross 0 hj) hbase
    | succ j ih =>
      intro hj
      have hj' : j < h := by omega
      exact (wsum_move (hcross (j+1) hj) (cross_swap (hcross j hj'))).trans
        ((wsum_swap _ _).trans (ih hj'))
  have ht : h - 1 + 1 = h := by omega
  have hlast : h - 1 < h := by omega
  have hf := path (h - 1) hlast
  have hs := hcross (h - 1) hlast
  rw [ht] at hf hs
  rw [← hf, wsum_swap (rows (h - 1)) (rows h)]
  exact wsum_apex (cross_swap hs) hap

private theorem layered {rows : ℕ → Fin n → Fin 3} (h : ℕ) (p : Fin 3) (hn : n % 2 = 1)
    (hcross : ∀ j < h, cross (rows j) (rows (j+1))) (hap : ∀ i, rows h i ≠ p)
    (hbase : ∀ i, rows 0 i ≠ rows 0 (i+1)) : False :=
  wsum_bottom (rows 0) hn (wsum_zero h p hcross hap fun i => ⟨hbase i,hbase i⟩)

private def HasEdge (E : List (Nat × Nat)) (u v : Nat) : Prop :=
  (u, v) ∈ E ∨ (v, u) ∈ E

private instance (E : List (Nat × Nat)) (u v : Nat) : Decidable (HasEdge E u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ E ∨ (v, u) ∈ E))

private theorem edge_ne {E : List (Nat × Nat)} {col : Nat → Fin 3}
    (proper : ∀ e ∈ E, col e.1 ≠ col e.2) {u v : Nat} (h : HasEdge E u v) :
    col u ≠ col v := by
  rcases h with h | h
  · exact proper (u,v) h
  · exact (proper (v,u) h).symm

private theorem obstruction (E : List (Nat × Nat)) (rows : Nat → Fin n → Nat)
    (h : Nat) (apex : Nat) (odd : n % 2 = 1)
    (base : ∀ i, HasEdge E (rows 0 i) (rows 0 (i + 1)))
    (between : ∀ j : Fin h, ∀ i, HasEdge E (rows j.val i) (rows (j.val + 1) (i + 1)) ∧
      HasEdge E (rows (j.val + 1) i) (rows j.val (i + 1)))
    (top : ∀ i, HasEdge E (rows h i) apex) :
    ¬ ∃ col : Nat → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, proper⟩
  apply layered (rows := fun j i => col (rows j i)) h (col apex) odd
  · intro j hj i
    exact ⟨edge_ne proper (between ⟨j,hj⟩ i).1, edge_ne proper (between ⟨j,hj⟩ i).2⟩
  · exact fun i => edge_ne proper (top i)
  · exact fun i => edge_ne proper (base i)

private theorem hajos (E : List (Nat × Nat)) (g u v : Nat)
    (left : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ((g,u) :: E), col e.1 ≠ col e.2)
    (right : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ((g,v) :: E), col e.1 ≠ col e.2)
    (join : HasEdge E u v) : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, proper⟩
  have eqLeft : col g = col u := by
    by_contra h
    apply left
    refine ⟨col, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h
    · exact proper e he
  have eqRight : col g = col v := by
    by_contra h
    apply right
    refine ⟨col, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h
    · exact proper e he
  exact edge_ne proper join (eqLeft.symm.trans eqRight)

private def part0 (j : Nat) (i : Fin 15) : Nat := (([[6, 29, 16, 28, 45, 22, 33, 85, 10, 58, 41, 79, 68, 9, 52], [76, 48, 12, 49, 1, 90, 15, 20, 19, 83, 14, 24, 86, 67, 21], [4, 13, 77, 40, 75, 47, 27, 78, 70, 50, 3, 80, 63, 7, 11], [59, 55, 72, 69, 0, 42, 36, 71, 54, 87, 26, 74, 88, 82, 81], [8, 56, 66, 44, 53, 18, 25, 61, 65, 51, 57, 89, 17, 30, 39], [64, 37, 38, 62, 5, 31, 2, 35, 84, 46, 23, 32, 73, 43, 34]] : List (List Nat)).getD j []).getD i.val 0

private theorem cert0 : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ([(0, 18), (0, 40), (0, 44), (0, 47), (1, 22), (1, 28), (1, 40), (1, 47), (2, 18), (2, 60), (2, 61), (3, 24), (3, 74), (3, 83), (3, 87), (4, 21), (4, 48), (4, 55), (4, 81), (5, 18), (5, 44), (5, 60), (6, 21), (6, 29), (6, 48), (6, 52), (7, 21), (7, 81), (7, 86), (7, 88), (8, 34), (8, 37), (8, 55), (8, 81), (9, 21), (9, 52), (9, 68), (9, 86), (10, 20), (10, 58), (10, 83), (10, 85), (11, 59), (11, 67), (11, 76), (11, 82), (12, 13), (12, 28), (12, 29), (12, 40), (13, 59), (13, 72), (13, 76), (14, 50), (14, 58), (14, 79), (14, 80), (15, 22), (15, 47), (15, 78), (15, 85), (16, 28), (16, 29), (16, 48), (16, 49), (17, 32), (17, 43), (17, 74), (17, 82), (18, 36), (19, 50), (19, 58), (19, 78), (19, 85), (20, 27), (20, 33), (20, 70), (22, 33), (22, 45), (23, 51), (23, 60), (23, 89), (24, 41), (24, 63), (24, 68), (25, 31), (25, 35), (25, 42), (25, 71), (26, 50), (26, 51), (26, 80), (26, 89), (27, 42), (27, 71), (27, 90), (28, 45), (29, 76), (30, 34), (30, 73), (30, 81), (30, 88), (31, 53), (31, 60), (32, 57), (32, 60), (33, 85), (33, 90), (34, 60), (35, 60), (35, 65), (36, 47), (36, 61), (36, 78), (37, 60), (37, 66), (38, 44), (38, 56), (38, 60), (39, 43), (39, 59), (39, 64), (39, 82), (40, 72), (41, 58), (41, 79), (41, 83), (42, 53), (42, 75), (43, 60), (44, 72), (45, 49), (45, 90), (46, 57), (46, 60), (46, 65), (48, 77), (49, 75), (49, 77), (50, 54), (51, 54), (51, 84), (52, 67), (52, 76), (53, 62), (53, 69), (54, 61), (54, 78), (55, 66), (55, 77), (56, 59), (56, 64), (56, 72), (57, 74), (57, 87), (60, 62), (60, 64), (60, 73), (60, 84), (61, 84), (62, 66), (63, 67), (63, 74), (63, 82), (65, 71), (65, 87), (66, 69), (67, 68), (68, 79), (69, 75), (69, 77), (70, 71), (70, 83), (70, 87), (73, 89), (75, 90), (79, 86), (80, 86), (80, 88), (88, 89)]), col e.1 ≠ col e.2 := by
  exact obstruction _ part0 5 60 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_lib_28003

theorem PEqualNP.Outside.L_lib_28003 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 18), (0, 40), (0, 44), (0, 47), (1, 22), (1, 28), (1, 40), (1, 47), (2, 18), (2, 60), (2, 61), (3, 24), (3, 74), (3, 83), (3, 87), (4, 21), (4, 48), (4, 55), (4, 81), (5, 18), (5, 44), (5, 60), (6, 21), (6, 29), (6, 48), (6, 52), (7, 21), (7, 81), (7, 86), (7, 88), (8, 34), (8, 37), (8, 55), (8, 81), (9, 21), (9, 52), (9, 68), (9, 86), (10, 20), (10, 58), (10, 83), (10, 85), (11, 59), (11, 67), (11, 76), (11, 82), (12, 13), (12, 28), (12, 29), (12, 40), (13, 59), (13, 72), (13, 76), (14, 50), (14, 58), (14, 79), (14, 80), (15, 22), (15, 47), (15, 78), (15, 85), (16, 28), (16, 29), (16, 48), (16, 49), (17, 32), (17, 43), (17, 74), (17, 82), (18, 36), (19, 50), (19, 58), (19, 78), (19, 85), (20, 27), (20, 33), (20, 70), (22, 33), (22, 45), (23, 51), (23, 60), (23, 89), (24, 41), (24, 63), (24, 68), (25, 31), (25, 35), (25, 42), (25, 71), (26, 50), (26, 51), (26, 80), (26, 89), (27, 42), (27, 71), (27, 90), (28, 45), (29, 76), (30, 34), (30, 73), (30, 81), (30, 88), (31, 53), (31, 60), (32, 57), (32, 60), (33, 85), (33, 90), (34, 60), (35, 60), (35, 65), (36, 47), (36, 61), (36, 78), (37, 60), (37, 66), (38, 44), (38, 56), (38, 60), (39, 43), (39, 59), (39, 64), (39, 82), (40, 72), (41, 58), (41, 79), (41, 83), (42, 53), (42, 75), (43, 60), (44, 72), (45, 49), (45, 90), (46, 57), (46, 60), (46, 65), (48, 77), (49, 75), (49, 77), (50, 54), (51, 54), (51, 84), (52, 67), (52, 76), (53, 62), (53, 69), (54, 61), (54, 78), (55, 66), (55, 77), (56, 59), (56, 64), (56, 72), (57, 74), (57, 87), (60, 62), (60, 64), (60, 73), (60, 84), (61, 84), (62, 66), (63, 67), (63, 74), (63, 82), (65, 71), (65, 87), (66, 69), (67, 68), (68, 79), (69, 75), (69, 77), (70, 71), (70, 83), (70, 87), (73, 89), (75, 90), (79, 86), (80, 86), (80, 88), (88, 89)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  exact PEqualNP.Outside.L_lib_28003.cert0
