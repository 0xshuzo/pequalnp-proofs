import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27646

def w (a b : Fin 3) : Int :=
  if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1

theorem w_anti (a b : Fin 3) : w a b + w b a = 0 := by
  revert a b; decide

theorem w_odd (a b : Fin 3) : a ≠ b → w a b % 2 = 1 := by
  revert a b; decide

theorem w_four (a b c d : Fin 3) :
    a ≠ b → b ≠ c → c ≠ d → d ≠ a → w a b + w b c = w a d + w d c := by
  revert a b c d; decide

theorem third_eq (a b c d : Fin 3) :
    a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by
  revert a b c d; decide

def zig (f g : Fin 7 → Fin 3) : Int :=
  (w (f 0) (g 1) + w (g 1) (f 2)) +
  (w (f 1) (g 2) + w (g 2) (f 3)) +
  (w (f 2) (g 3) + w (g 3) (f 4)) +
  (w (f 3) (g 4) + w (g 4) (f 5)) +
  (w (f 4) (g 5) + w (g 5) (f 6)) +
  (w (f 5) (g 6) + w (g 6) (f 0)) +
  (w (f 6) (g 0) + w (g 0) (f 1))

theorem zig_step (f g h : Fin 7 → Fin 3)
    (hfg : ∀ j : Fin 7, f (j - 1) ≠ g j ∧ g j ≠ f (j + 1))
    (hgh : ∀ j : Fin 7, g (j - 1) ≠ h j ∧ h j ≠ g (j + 1)) :
    zig f g = zig g h := by
  have q0 := w_four (g 6) (f 0) (g 1) (h 0) (hfg 6).2 (hfg 1).1 (hgh 0).2.symm (hgh 0).1.symm
  have q1 := w_four (g 0) (f 1) (g 2) (h 1) (hfg 0).2 (hfg 2).1 (hgh 1).2.symm (hgh 1).1.symm
  have q2 := w_four (g 1) (f 2) (g 3) (h 2) (hfg 1).2 (hfg 3).1 (hgh 2).2.symm (hgh 2).1.symm
  have q3 := w_four (g 2) (f 3) (g 4) (h 3) (hfg 2).2 (hfg 4).1 (hgh 3).2.symm (hgh 3).1.symm
  have q4 := w_four (g 3) (f 4) (g 5) (h 4) (hfg 3).2 (hfg 5).1 (hgh 4).2.symm (hgh 4).1.symm
  have q5 := w_four (g 4) (f 5) (g 6) (h 5) (hfg 4).2 (hfg 6).1 (hgh 5).2.symm (hgh 5).1.symm
  have q6 := w_four (g 5) (f 6) (g 0) (h 6) (hfg 5).2 (hfg 0).1 (hgh 6).2.symm (hgh 6).1.symm
  unfold zig
  omega

theorem zig_apex (f g : Fin 7 → Fin 3) (a : Fin 3)
    (hfg : ∀ j : Fin 7, f (j - 1) ≠ g j ∧ g j ≠ f (j + 1))
    (ha : ∀ j : Fin 7, g j ≠ a) :
    zig f g = 0 := by
  have q0 := w_four (g 6) (f 0) (g 1) a (hfg 6).2 (hfg 1).1 (ha 1) (ha 6).symm
  have q1 := w_four (g 0) (f 1) (g 2) a (hfg 0).2 (hfg 2).1 (ha 2) (ha 0).symm
  have q2 := w_four (g 1) (f 2) (g 3) a (hfg 1).2 (hfg 3).1 (ha 3) (ha 1).symm
  have q3 := w_four (g 2) (f 3) (g 4) a (hfg 2).2 (hfg 4).1 (ha 4) (ha 2).symm
  have q4 := w_four (g 3) (f 4) (g 5) a (hfg 3).2 (hfg 5).1 (ha 5) (ha 3).symm
  have q5 := w_four (g 4) (f 5) (g 6) a (hfg 4).2 (hfg 6).1 (ha 6) (ha 4).symm
  have q6 := w_four (g 5) (f 6) (g 0) a (hfg 5).2 (hfg 0).1 (ha 0) (ha 5).symm
  have a0 := w_anti (g 0) a
  have a1 := w_anti (g 1) a
  have a2 := w_anti (g 2) a
  have a3 := w_anti (g 3) a
  have a4 := w_anti (g 4) a
  have a5 := w_anti (g 5) a
  have a6 := w_anti (g 6) a
  unfold zig
  omega

theorem zig_cycle_ne_zero (f g : Fin 7 → Fin 3)
    (hfg : ∀ j : Fin 7, f (j - 1) ≠ g j ∧ g j ≠ f (j + 1))
    (hc : ∀ j : Fin 7, f j ≠ f (j + 1)) :
    zig f g ≠ 0 := by
  have q0 := w_four (f 6) (g 0) (f 1) (f 0) (hfg 0).1 (hfg 0).2 (hc 0).symm (hc 6).symm
  have q1 := w_four (f 0) (g 1) (f 2) (f 1) (hfg 1).1 (hfg 1).2 (hc 1).symm (hc 0).symm
  have q2 := w_four (f 1) (g 2) (f 3) (f 2) (hfg 2).1 (hfg 2).2 (hc 2).symm (hc 1).symm
  have q3 := w_four (f 2) (g 3) (f 4) (f 3) (hfg 3).1 (hfg 3).2 (hc 3).symm (hc 2).symm
  have q4 := w_four (f 3) (g 4) (f 5) (f 4) (hfg 4).1 (hfg 4).2 (hc 4).symm (hc 3).symm
  have q5 := w_four (f 4) (g 5) (f 6) (f 5) (hfg 5).1 (hfg 5).2 (hc 5).symm (hc 4).symm
  have q6 := w_four (f 5) (g 6) (f 0) (f 6) (hfg 6).1 (hfg 6).2 (hc 6).symm (hc 5).symm
  have o0 := w_odd (f 0) (f 1) (hc 0)
  have o1 := w_odd (f 1) (f 2) (hc 1)
  have o2 := w_odd (f 2) (f 3) (hc 2)
  have o3 := w_odd (f 3) (f 4) (hc 3)
  have o4 := w_odd (f 4) (f 5) (hc 4)
  have o5 := w_odd (f 5) (f 6) (hc 5)
  have o6 := w_odd (f 6) (f 0) (hc 6)
  unfold zig
  omega

theorem ne_of_memEdge {E : List (ℕ × ℕ)} {col : ℕ → Fin 3}
    (hc : ∀ e ∈ E, col e.1 ≠ col e.2) {u v : ℕ}
    (h : E.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) :
    col u ≠ col v := by
  rw [List.any_eq_true] at h
  rcases h with ⟨⟨a, b⟩, hab, hcond⟩
  have hne := hc (a, b) hab
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
  rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne
  · exact Ne.symm hne

def v0 : Fin 7 → ℕ
  | 0 => 35 | 1 => 3 | 2 => 45 | 3 => 43 | 4 => 18 | 5 => 33 | 6 => 14

def v1 : Fin 7 → ℕ
  | 0 => 24 | 1 => 37 | 2 => 31 | 3 => 10 | 4 => 23 | 5 => 20 | 6 => 47

def v2 : Fin 7 → ℕ
  | 0 => 5 | 1 => 51 | 2 => 0 | 3 => 1 | 4 => 7 | 5 => 8 | 6 => 30

def v3 : Fin 7 → ℕ
  | 0 => 16 | 1 => 13 | 2 => 38 | 3 => 48 | 4 => 17 | 5 => 6 | 6 => 42

def v4 : Fin 7 → ℕ
  | 0 => 12 | 1 => 34 | 2 => 44 | 3 => 21 | 4 => 50 | 5 => 32 | 6 => 9

def v5 : Fin 7 → ℕ
  | 0 => 53 | 1 => 26 | 2 => 52 | 3 => 46 | 4 => 39 | 5 => 2 | 6 => 4

end PEqualNP.Outside.L_lib_27646

open PEqualNP.Outside.L_lib_27646

theorem PEqualNP.Outside.L_lib_27646 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 13), (0, 15), (0, 37), (0, 48), (1, 17), (1, 23), (1, 31), (1, 38), (2, 9), (2, 22), (2, 50), (3, 24), (3, 31), (3, 35), (3, 45), (4, 12), (4, 22), (4, 32), (5, 10), (5, 13), (5, 37), (5, 42), (5, 47), (5, 50), (6, 7), (6, 9), (6, 30), (6, 50), (7, 10), (7, 20), (7, 31), (7, 48), (8, 17), (8, 23), (8, 42), (8, 47), (9, 16), (9, 41), (9, 45), (9, 53), (10, 11), (10, 18), (10, 19), (10, 27), (10, 45), (10, 49), (11, 19), (11, 30), (11, 49), (12, 13), (12, 26), (12, 42), (13, 44), (14, 20), (14, 24), (14, 33), (14, 35), (15, 28), (15, 40), (15, 49), (16, 30), (16, 34), (16, 36), (16, 51), (17, 21), (17, 32), (18, 20), (18, 33), (18, 43), (19, 28), (19, 29), (19, 36), (20, 30), (21, 38), (21, 39), (21, 52), (22, 23), (22, 26), (22, 39), (22, 46), (22, 52), (22, 53), (23, 33), (23, 43), (24, 30), (24, 51), (25, 27), (25, 28), (25, 36), (26, 44), (27, 29), (28, 29), (28, 36), (31, 43), (31, 51), (32, 39), (32, 42), (33, 47), (34, 38), (34, 52), (34, 53), (35, 37), (35, 40), (35, 41), (35, 47), (37, 40), (37, 45), (38, 47), (38, 51), (40, 49), (41, 52), (43, 45), (44, 46), (44, 48), (46, 50), (48, 50)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hc⟩
  have e_10_11 : col 10 ≠ col 11 := ne_of_memEdge hc (by decide)
  have e_10_19 : col 10 ≠ col 19 := ne_of_memEdge hc (by decide)
  have e_11_19 : col 11 ≠ col 19 := ne_of_memEdge hc (by decide)
  have e_10_49 : col 10 ≠ col 49 := ne_of_memEdge hc (by decide)
  have e_11_49 : col 11 ≠ col 49 := ne_of_memEdge hc (by decide)
  have e_28_36 : col 28 ≠ col 36 := ne_of_memEdge hc (by decide)
  have e_25_28 : col 25 ≠ col 28 := ne_of_memEdge hc (by decide)
  have e_25_36 : col 25 ≠ col 36 := ne_of_memEdge hc (by decide)
  have e_19_28 : col 19 ≠ col 28 := ne_of_memEdge hc (by decide)
  have e_19_36 : col 19 ≠ col 36 := ne_of_memEdge hc (by decide)
  have e_10_27 : col 10 ≠ col 27 := ne_of_memEdge hc (by decide)
  have e_25_27 : col 25 ≠ col 27 := ne_of_memEdge hc (by decide)
  have e_19_29 : col 19 ≠ col 29 := ne_of_memEdge hc (by decide)
  have e_27_29 : col 27 ≠ col 29 := ne_of_memEdge hc (by decide)
  have e_28_29 : col 28 ≠ col 29 := ne_of_memEdge hc (by decide)
  have e_15_28 : col 15 ≠ col 28 := ne_of_memEdge hc (by decide)
  have e_15_49 : col 15 ≠ col 49 := ne_of_memEdge hc (by decide)
  have e_0_15 : col 0 ≠ col 15 := ne_of_memEdge hc (by decide)
  have h49 : col 49 = col 19 :=
    third_eq (col 10) (col 11) (col 49) (col 19) e_10_11 e_10_49.symm e_11_49.symm e_10_19.symm e_11_19.symm
  have h25 : col 25 = col 19 :=
    third_eq (col 28) (col 36) (col 25) (col 19) e_28_36 e_25_28 e_25_36 e_19_28 e_19_36
  have h27 : col 27 = col 11 :=
    third_eq (col 10) (col 19) (col 27) (col 11) e_10_19 e_10_27.symm (h25 ▸ e_25_27.symm) e_10_11.symm e_11_19
  have h29 : col 29 = col 10 :=
    third_eq (col 19) (col 11) (col 29) (col 10) e_11_19.symm e_19_29.symm (h27 ▸ e_27_29.symm) e_10_19 e_10_11
  have h28 : col 28 = col 11 :=
    third_eq (col 10) (col 19) (col 28) (col 11) e_10_19 (h29 ▸ e_28_29) e_19_28.symm e_10_11.symm e_11_19
  have h15 : col 15 = col 10 :=
    third_eq (col 11) (col 19) (col 15) (col 10) e_11_19 (h28 ▸ e_15_28) (h49 ▸ e_15_49) e_10_11 e_10_19
  have h_virt : col 0 ≠ col 10 := h15 ▸ e_0_15
  have h0c : ∀ j : Fin 7, col (v0 j) ≠ col (v0 (j + 1)) := fun j =>
    ne_of_memEdge hc (by revert j; decide)
  have h01 : ∀ j : Fin 7, col (v0 (j - 1)) ≠ col (v1 j) ∧ col (v1 j) ≠ col (v0 (j + 1)) := fun j =>
    ⟨ne_of_memEdge hc (by revert j; decide), ne_of_memEdge hc (by revert j; decide)⟩
  have h12 : ∀ j : Fin 7, col (v1 (j - 1)) ≠ col (v2 j) ∧ col (v2 j) ≠ col (v1 (j + 1)) := by
    intro j
    constructor
    · exact ne_of_memEdge hc (by revert j; decide)
    · by_cases hj : j = 2
      · subst hj; exact h_virt
      · exact ne_of_memEdge hc (by revert j hj; decide)
  have h23 : ∀ j : Fin 7, col (v2 (j - 1)) ≠ col (v3 j) ∧ col (v3 j) ≠ col (v2 (j + 1)) := fun j =>
    ⟨ne_of_memEdge hc (by revert j; decide), ne_of_memEdge hc (by revert j; decide)⟩
  have h34 : ∀ j : Fin 7, col (v3 (j - 1)) ≠ col (v4 j) ∧ col (v4 j) ≠ col (v3 (j + 1)) := fun j =>
    ⟨ne_of_memEdge hc (by revert j; decide), ne_of_memEdge hc (by revert j; decide)⟩
  have h45 : ∀ j : Fin 7, col (v4 (j - 1)) ≠ col (v5 j) ∧ col (v5 j) ≠ col (v4 (j + 1)) := fun j =>
    ⟨ne_of_memEdge hc (by revert j; decide), ne_of_memEdge hc (by revert j; decide)⟩
  have h5a : ∀ j : Fin 7, col (v5 j) ≠ col 22 := fun j =>
    ne_of_memEdge hc (by revert j; decide)
  have s01 := zig_step (fun j => col (v0 j)) (fun j => col (v1 j)) (fun j => col (v2 j)) h01 h12
  have s12 := zig_step (fun j => col (v1 j)) (fun j => col (v2 j)) (fun j => col (v3 j)) h12 h23
  have s23 := zig_step (fun j => col (v2 j)) (fun j => col (v3 j)) (fun j => col (v4 j)) h23 h34
  have s34 := zig_step (fun j => col (v3 j)) (fun j => col (v4 j)) (fun j => col (v5 j)) h34 h45
  have s45 := zig_apex (fun j => col (v4 j)) (fun j => col (v5 j)) (col 22) h45 h5a
  have hne := zig_cycle_ne_zero (fun j => col (v0 j)) (fun j => col (v1 j)) h01 h0c
  omega
