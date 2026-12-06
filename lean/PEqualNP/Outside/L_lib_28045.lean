import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28045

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

private def part0 (j : Nat) (i : Fin 19) : Nat := (([[5, 12, 87, 55, 73, 51, 74, 79, 53, 66, 78, 58, 27, 22, 46, 88, 15, 93, 39], [70, 35, 42, 16, 43, 20, 13, 14, 7, 82, 4, 38, 29, 19, 61, 6, 45, 90, 77], [40, 52, 64, 18, 10, 34, 24, 72, 8, 11, 48, 57, 96, 65, 3, 2, 32, 47, 54], [81, 67, 91, 86, 30, 26, 9, 50, 60, 33, 62, 1, 76, 56, 59, 84, 71, 28, 49], [85, 83, 36, 44, 95, 63, 92, 89, 68, 31, 25, 69, 75, 80, 0, 17, 37, 21, 94]] : List (List Nat)).getD j []).getD i.val 0

private theorem cert0 : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ([(0, 41), (0, 56), (0, 84), (1, 25), (1, 48), (1, 75), (1, 96), (2, 45), (2, 59), (2, 61), (2, 71), (3, 6), (3, 19), (3, 56), (3, 84), (4, 11), (4, 57), (4, 58), (4, 66), (5, 12), (5, 35), (5, 39), (5, 77), (6, 15), (6, 32), (6, 46), (7, 11), (7, 66), (7, 72), (7, 79), (8, 14), (8, 33), (8, 50), (8, 82), (9, 34), (9, 63), (9, 72), (9, 89), (10, 16), (10, 20), (10, 26), (10, 86), (11, 60), (11, 62), (12, 42), (12, 70), (12, 87), (13, 34), (13, 51), (13, 72), (13, 79), (14, 24), (14, 53), (14, 74), (15, 88), (15, 90), (15, 93), (16, 64), (16, 73), (16, 87), (17, 41), (17, 59), (17, 71), (18, 30), (18, 42), (18, 43), (18, 91), (19, 27), (19, 46), (19, 96), (20, 24), (20, 73), (20, 74), (21, 41), (21, 49), (21, 71), (22, 27), (22, 29), (22, 46), (22, 61), (23, 83), (23, 85), (23, 95), (24, 26), (24, 50), (25, 33), (25, 41), (26, 92), (26, 95), (27, 38), (27, 58), (28, 32), (28, 37), (28, 54), (28, 94), (29, 57), (29, 58), (29, 65), (30, 34), (30, 44), (30, 63), (31, 41), (31, 60), (31, 62), (32, 84), (32, 90), (33, 48), (33, 68), (34, 43), (35, 40), (35, 64), (35, 87), (36, 41), (36, 67), (36, 86), (37, 41), (37, 84), (38, 48), (38, 78), (38, 96), (39, 70), (39, 90), (39, 93), (40, 49), (40, 67), (40, 77), (41, 44), (41, 63), (41, 68), (41, 69), (41, 75), (41, 80), (41, 83), (41, 85), (41, 89), (41, 92), (41, 94), (41, 95), (42, 52), (42, 55), (43, 51), (43, 55), (44, 91), (45, 47), (45, 88), (45, 93), (46, 88), (47, 49), (47, 71), (47, 77), (48, 82), (49, 85), (50, 68), (50, 92), (51, 73), (51, 74), (52, 70), (52, 81), (52, 91), (53, 66), (53, 79), (53, 82), (54, 70), (54, 81), (54, 90), (55, 73), (55, 87), (56, 75), (56, 96), (57, 62), (57, 76), (58, 78), (59, 65), (59, 80), (60, 72), (60, 89), (61, 65), (61, 88), (62, 69), (64, 67), (64, 86), (65, 76), (66, 78), (67, 85), (69, 76), (74, 79), (76, 80), (77, 93), (78, 82), (81, 83), (81, 94), (83, 91), (86, 95)]), col e.1 ≠ col e.2 := by
  exact obstruction _ part0 4 41 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_lib_28045

theorem PEqualNP.Outside.L_lib_28045 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 41), (0, 56), (0, 84), (1, 25), (1, 48), (1, 75), (1, 96), (2, 45), (2, 59), (2, 61), (2, 71), (3, 6), (3, 19), (3, 56), (3, 84), (4, 11), (4, 57), (4, 58), (4, 66), (5, 12), (5, 35), (5, 39), (5, 77), (6, 15), (6, 32), (6, 46), (7, 11), (7, 66), (7, 72), (7, 79), (8, 14), (8, 33), (8, 50), (8, 82), (9, 34), (9, 63), (9, 72), (9, 89), (10, 16), (10, 20), (10, 26), (10, 86), (11, 60), (11, 62), (12, 42), (12, 70), (12, 87), (13, 34), (13, 51), (13, 72), (13, 79), (14, 24), (14, 53), (14, 74), (15, 88), (15, 90), (15, 93), (16, 64), (16, 73), (16, 87), (17, 41), (17, 59), (17, 71), (18, 30), (18, 42), (18, 43), (18, 91), (19, 27), (19, 46), (19, 96), (20, 24), (20, 73), (20, 74), (21, 41), (21, 49), (21, 71), (22, 27), (22, 29), (22, 46), (22, 61), (23, 83), (23, 85), (23, 95), (24, 26), (24, 50), (25, 33), (25, 41), (26, 92), (26, 95), (27, 38), (27, 58), (28, 32), (28, 37), (28, 54), (28, 94), (29, 57), (29, 58), (29, 65), (30, 34), (30, 44), (30, 63), (31, 41), (31, 60), (31, 62), (32, 84), (32, 90), (33, 48), (33, 68), (34, 43), (35, 40), (35, 64), (35, 87), (36, 41), (36, 67), (36, 86), (37, 41), (37, 84), (38, 48), (38, 78), (38, 96), (39, 70), (39, 90), (39, 93), (40, 49), (40, 67), (40, 77), (41, 44), (41, 63), (41, 68), (41, 69), (41, 75), (41, 80), (41, 83), (41, 85), (41, 89), (41, 92), (41, 94), (41, 95), (42, 52), (42, 55), (43, 51), (43, 55), (44, 91), (45, 47), (45, 88), (45, 93), (46, 88), (47, 49), (47, 71), (47, 77), (48, 82), (49, 85), (50, 68), (50, 92), (51, 73), (51, 74), (52, 70), (52, 81), (52, 91), (53, 66), (53, 79), (53, 82), (54, 70), (54, 81), (54, 90), (55, 73), (55, 87), (56, 75), (56, 96), (57, 62), (57, 76), (58, 78), (59, 65), (59, 80), (60, 72), (60, 89), (61, 65), (61, 88), (62, 69), (64, 67), (64, 86), (65, 76), (66, 78), (67, 85), (69, 76), (74, 79), (76, 80), (77, 93), (78, 82), (81, 83), (81, 94), (83, 91), (86, 95)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  exact PEqualNP.Outside.L_lib_28045.cert0
