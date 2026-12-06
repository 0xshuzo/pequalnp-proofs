import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27978

def s (a b : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1
  else if (b.val + 1) % 3 = a.val then -1
  else 0

lemma s_antisymm (a b : Fin 3) : s a b = - s b a := by
  fin_cases a <;> fin_cases b <;> decide

lemma s_mod_two (a b : Fin 3) (h : a ≠ b) : s a b % 2 = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [s]

lemma s_four_cycle (a b c d : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    s a b + s b c + s c d + s d a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [s]

lemma fin3_ne_eq (a b d p : Fin 3)
    (hap : a ≠ p) (hbp : b ≠ p) (hdp : d ≠ p) (hab : a ≠ b) (hbd : b ≠ d) :
    a = d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases p <;> simp_all

lemma sum_range_shift (f : ℕ → ℤ) (c : ℕ) (h : f c = f 0) :
    ∑ i ∈ Finset.range c, f (i + 1) = ∑ i ∈ Finset.range c, f i := by
  have h1 := Finset.sum_range_succ f c
  have h2 := Finset.sum_range_succ' f c
  linarith

lemma sum_range_mod_two (f : ℕ → ℤ) (n : ℕ) (h : ∀ i < n, f i % 2 = 1) :
    (∑ i ∈ Finset.range n, f i) % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : f k % 2 = 1 := h k (Nat.lt_succ_self k)
    have ih' : (∑ i ∈ Finset.range k, f i) % 2 = (k : ℤ) % 2 :=
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    push_cast
    omega

lemma layered_color_absurd (c r : ℕ) (v : ℕ → ℕ → Fin 3) (apex : Fin 3)
    (hodd : c % 2 = 1) (_hc : 3 ≤ c) (hr : 1 ≤ r)
    (hv_per : ∀ j i, v j (i + c) = v j i)
    (hv0 : ∀ i, v 0 i ≠ v 0 (i + 1))
    (hv_up_r : ∀ j i, j + 1 < r → v (j + 1) i ≠ v j (i + 1))
    (hv_up_l : ∀ j i, j + 1 < r → v (j + 1) (i + 1) ≠ v j i)
    (hv_apex : ∀ i, apex ≠ v (r - 1) i) : False := by
  by_cases hr1 : r = 1
  · subst hr1
    have h2 : ∀ i, v 0 (i + 2) = v 0 i := by
      intro i
      exact (fin3_ne_eq
        (v 0 i) (v 0 (i + 1)) (v 0 (i + 2)) apex
        (Ne.symm (hv_apex i))
        (Ne.symm (hv_apex (i + 1)))
        (Ne.symm (hv_apex (i + 2)))
        (hv0 i)
        (hv0 (i + 1))).symm
    have heven : ∀ k, v 0 (2 * k) = v 0 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstep2 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hstep2, h2, ih]
    have hne := hv0 (2 * (c / 2))
    have hc_eq : 2 * (c / 2) + 1 = c := by omega
    rw [heven (c / 2), hc_eq] at hne
    have hvc : v 0 c = v 0 0 := by
      simpa using hv_per 0 0
    exact hne hvc.symm
  · have hr2 : 2 ≤ r := by omega
    let T : ℤ := ∑ i ∈ Finset.range c, s (v 0 i) (v 0 (i + 1))
    let Z : ℕ → ℤ := fun j => ∑ i ∈ Finset.range c,
      (s (v j i) (v (j + 1) (i + 1)) + s (v (j + 1) (i + 1)) (v j (i + 2)))
    have hT_odd : T % 2 = 1 := by
      have hm := sum_range_mod_two
        (fun i => s (v 0 i) (v 0 (i + 1))) c
        (fun i _ => s_mod_two _ _ (hv0 i))
      have hcmod : (c : ℤ) % 2 = 1 := by omega
      dsimp [T]
      omega
    have hZ0 : Z 0 = 2 * T := by
      have hterm : ∀ i,
          s (v 0 i) (v 1 (i + 1)) + s (v 1 (i + 1)) (v 0 (i + 2)) =
          s (v 0 i) (v 0 (i + 1)) + s (v 0 (i + 1)) (v 0 (i + 2)) := by
        intro i
        have hcyc := s_four_cycle
          (v 0 i) (v 0 (i + 1)) (v 0 (i + 2)) (v 1 (i + 1))
          (hv0 i)
          (hv0 (i + 1))
          (Ne.symm (hv_up_r 0 (i + 1) (by omega)))
          (hv_up_l 0 i (by omega))
        have ha1 := s_antisymm (v 0 i) (v 1 (i + 1))
        have ha2 := s_antisymm (v 1 (i + 1)) (v 0 (i + 2))
        linarith
      have hshift :
          ∑ i ∈ Finset.range c, s (v 0 (i + 1)) (v 0 (i + 2)) = T := by
        have hp : s (v 0 c) (v 0 (c + 1)) = s (v 0 0) (v 0 1) := by
          have h1 : v 0 c = v 0 0 := by simpa using hv_per 0 0
          have h2 : v 0 (c + 1) = v 0 1 := by simpa [Nat.add_comm] using hv_per 0 1
          rw [h1, h2]
        exact sum_range_shift (fun i => s (v 0 i) (v 0 (i + 1))) c hp
      dsimp [Z]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [hshift]
      dsimp [T]
      ring
    have hZ_step : ∀ j, j + 2 < r → Z (j + 1) = Z j := by
      intro j hj
      have hterm : ∀ i,
          s (v (j + 1) i) (v (j + 2) (i + 1)) + s (v (j + 2) (i + 1)) (v (j + 1) (i + 2)) =
          s (v j (i + 1)) (v (j + 1) (i + 2)) + s (v (j + 1) i) (v j (i + 1)) := by
        intro i
        have hcyc := s_four_cycle
          (v (j + 1) i) (v (j + 2) (i + 1)) (v (j + 1) (i + 2)) (v j (i + 1))
          (Ne.symm (hv_up_l (j + 1) i (by omega)))
          (hv_up_r (j + 1) (i + 1) (by omega))
          (hv_up_l j (i + 1) (by omega))
          (Ne.symm (hv_up_r j i (by omega)))
        have ha1 := s_antisymm (v j (i + 1)) (v (j + 1) (i + 2))
        have ha2 := s_antisymm (v (j + 1) i) (v j (i + 1))
        linarith
      have hshift1 :
          ∑ i ∈ Finset.range c, s (v j (i + 1)) (v (j + 1) (i + 2)) =
          ∑ i ∈ Finset.range c, s (v j i) (v (j + 1) (i + 1)) := by
        have hp : s (v j c) (v (j + 1) (c + 1)) = s (v j 0) (v (j + 1) 1) := by
          have h1 : v j c = v j 0 := by simpa using hv_per j 0
          have h2 : v (j + 1) (c + 1) = v (j + 1) 1 := by
            simpa [Nat.add_comm] using hv_per (j + 1) 1
          rw [h1, h2]
        exact sum_range_shift (fun i => s (v j i) (v (j + 1) (i + 1))) c hp
      have hshift2 :
          ∑ i ∈ Finset.range c, s (v (j + 1) (i + 1)) (v j (i + 2)) =
          ∑ i ∈ Finset.range c, s (v (j + 1) i) (v j (i + 1)) := by
        have hp : s (v (j + 1) c) (v j (c + 1)) = s (v (j + 1) 0) (v j 1) := by
          have h1 : v (j + 1) c = v (j + 1) 0 := by simpa using hv_per (j + 1) 0
          have h2 : v j (c + 1) = v j 1 := by simpa [Nat.add_comm] using hv_per j 1
          rw [h1, h2]
        exact sum_range_shift (fun i => s (v (j + 1) i) (v j (i + 1))) c hp
      dsimp [Z]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [hshift1, ← hshift2]
    have hZ_eq : ∀ j, j + 1 < r → Z j = Z 0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [hZ_step j (by omega), ih (by omega)]
    have hZ_top : Z (r - 2) = 0 := by
      set k := r - 2
      have hk1 : k + 1 = r - 1 := by omega
      have hkr : k + 1 < r := by omega
      have hterm : ∀ i,
          s (v k (i + 1)) (v (k + 1) (i + 2)) + s (v (k + 1) i) (v k (i + 1)) =
          s (v (k + 1) i) apex - s (v (k + 1) (i + 2)) apex := by
        intro i
        have hap1 : v (k + 1) i ≠ apex := by
          rw [hk1]; exact Ne.symm (hv_apex i)
        have hap2 : apex ≠ v (k + 1) (i + 2) := by
          rw [hk1]; exact hv_apex (i + 2)
        have hcyc := s_four_cycle
          (v (k + 1) i) apex (v (k + 1) (i + 2)) (v k (i + 1))
          hap1
          hap2
          (hv_up_l k (i + 1) hkr)
          (Ne.symm (hv_up_r k i hkr))
        have ha1 := s_antisymm (v k (i + 1)) (v (k + 1) (i + 2))
        have ha2 := s_antisymm (v (k + 1) i) (v k (i + 1))
        have ha3 := s_antisymm (v (k + 1) (i + 2)) apex
        linarith
      have hshift1 :
          ∑ i ∈ Finset.range c, s (v k (i + 1)) (v (k + 1) (i + 2)) =
          ∑ i ∈ Finset.range c, s (v k i) (v (k + 1) (i + 1)) := by
        have hp : s (v k c) (v (k + 1) (c + 1)) = s (v k 0) (v (k + 1) 1) := by
          have h1 : v k c = v k 0 := by simpa using hv_per k 0
          have h2 : v (k + 1) (c + 1) = v (k + 1) 1 := by
            simpa [Nat.add_comm] using hv_per (k + 1) 1
          rw [h1, h2]
        exact sum_range_shift (fun i => s (v k i) (v (k + 1) (i + 1))) c hp
      have hshift2 :
          ∑ i ∈ Finset.range c, s (v (k + 1) (i + 1)) (v k (i + 2)) =
          ∑ i ∈ Finset.range c, s (v (k + 1) i) (v k (i + 1)) := by
        have hp : s (v (k + 1) c) (v k (c + 1)) = s (v (k + 1) 0) (v k 1) := by
          have h1 : v (k + 1) c = v (k + 1) 0 := by simpa using hv_per (k + 1) 0
          have h2 : v k (c + 1) = v k 1 := by simpa [Nat.add_comm] using hv_per k 1
          rw [h1, h2]
        exact sum_range_shift (fun i => s (v (k + 1) i) (v k (i + 1))) c hp
      have hap_shift1 :
          ∑ i ∈ Finset.range c, s (v (k + 1) (i + 1)) apex =
          ∑ i ∈ Finset.range c, s (v (k + 1) i) apex := by
        have hp : s (v (k + 1) c) apex = s (v (k + 1) 0) apex := by
          have h1 : v (k + 1) c = v (k + 1) 0 := by simpa using hv_per (k + 1) 0
          rw [h1]
        exact sum_range_shift (fun i => s (v (k + 1) i) apex) c hp
      have hap_shift2 :
          ∑ i ∈ Finset.range c, s (v (k + 1) (i + 2)) apex =
          ∑ i ∈ Finset.range c, s (v (k + 1) (i + 1)) apex := by
        have hp : s (v (k + 1) (c + 1)) apex = s (v (k + 1) 1) apex := by
          have h1 : v (k + 1) (c + 1) = v (k + 1) 1 := by
            simpa [Nat.add_comm] using hv_per (k + 1) 1
          rw [h1]
        exact sum_range_shift (fun i => s (v (k + 1) (i + 1)) apex) c hp
      have hsum :
          ∑ i ∈ Finset.range c,
            (s (v k (i + 1)) (v (k + 1) (i + 2)) + s (v (k + 1) i) (v k (i + 1))) = 0 := by
        simp_rw [hterm, Finset.sum_sub_distrib]
        rw [hap_shift2, hap_shift1, sub_self]
      rw [Finset.sum_add_distrib, hshift1, ← hshift2, ← Finset.sum_add_distrib] at hsum
      exact hsum
    have hZ_r2 : Z (r - 2) = Z 0 := hZ_eq (r - 2) (by omega)
    omega

def adj (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

lemma col_ne_of_adj {E : List (ℕ × ℕ)} {col : ℕ → Fin 3}
    (hcol : ∀ e ∈ E, col e.1 ≠ col e.2) {u v : ℕ} (h : adj E u v = true) :
    col u ≠ col v := by
  simp only [adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hcol e he
  · exact Ne.symm (hcol e he)

def getN {α : Type} : List α → ℕ → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => getN xs n d

def vert (layers : List (List ℕ)) (j i : ℕ) : ℕ :=
  getN (getN layers j []) (i % 7) 0

lemma vert_mod (layers : List (List ℕ)) (j i : ℕ) :
    vert layers j i = vert layers j (i % 7) := by
  simp [vert]

lemma vert_succ_mod (layers : List (List ℕ)) (j i : ℕ) :
    vert layers j (i + 1) = vert layers j (i % 7 + 1) := by
  simp [vert, Nat.add_mod]

def checkLayer0 (E : List (ℕ × ℕ)) (layers : List (List ℕ)) : Bool :=
  (List.range 7).all (fun i => adj E (vert layers 0 i) (vert layers 0 (i + 1)))

def checkUpR (E : List (ℕ × ℕ)) (r : ℕ) (layers : List (List ℕ)) : Bool :=
  (List.range (r - 1)).all (fun j =>
    (List.range 7).all (fun i => adj E (vert layers (j + 1) i) (vert layers j (i + 1))))

def checkUpL (E : List (ℕ × ℕ)) (r : ℕ) (layers : List (List ℕ)) : Bool :=
  (List.range (r - 1)).all (fun j =>
    (List.range 7).all (fun i => adj E (vert layers (j + 1) (i + 1)) (vert layers j i)))

def checkApex (E : List (ℕ × ℕ)) (r : ℕ) (layers : List (List ℕ)) (ap : ℕ) : Bool :=
  (List.range 7).all (fun i => adj E ap (vert layers (r - 1) i))

def checkLayered (E : List (ℕ × ℕ)) (r : ℕ) (layers : List (List ℕ)) (ap : ℕ) : Bool :=
  checkLayer0 E layers && checkUpR E r layers && checkUpL E r layers && checkApex E r layers ap

lemma layered_absurd_of_check (E : List (ℕ × ℕ)) (r : ℕ) (layers : List (List ℕ)) (ap : ℕ)
    (hr : 1 ≤ r) (hchk : checkLayered E r layers ap = true)
    (col : ℕ → Fin 3) (hcol : ∀ e ∈ E, col e.1 ≠ col e.2) : False := by
  simp only [checkLayered, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨h0, hur⟩, hul⟩, hap⟩
  refine layered_color_absurd 7 r (fun j i => col (vert layers j i)) (col ap)
    (by decide) (by decide) hr ?_ ?_ ?_ ?_ ?_
  · intro j i
    simp [vert, Nat.add_mod_right]
  · intro i
    simp only [checkLayer0, List.all_eq_true, List.mem_range] at h0
    have ha := h0 (i % 7) (Nat.mod_lt i (by decide))
    rw [vert_mod layers 0 i, vert_succ_mod layers 0 i]
    exact col_ne_of_adj hcol ha
  · intro j i hj
    simp only [checkUpR, List.all_eq_true, List.mem_range] at hur
    have ha := hur j (by omega) (i % 7) (Nat.mod_lt i (by decide))
    rw [vert_mod layers (j + 1) i, vert_succ_mod layers j i]
    exact col_ne_of_adj hcol ha
  · intro j i hj
    simp only [checkUpL, List.all_eq_true, List.mem_range] at hul
    have ha := hul j (by omega) (i % 7) (Nat.mod_lt i (by decide))
    rw [vert_succ_mod layers (j + 1) i, vert_mod layers j i]
    exact col_ne_of_adj hcol ha
  · intro i
    simp only [checkApex, List.all_eq_true, List.mem_range] at hap
    have ha := hap (i % 7) (Nat.mod_lt i (by decide))
    rw [vert_mod layers (r - 1) i]
    exact col_ne_of_adj hcol ha

def layers64 : List (List ℕ) :=
  [ [44, 69, 58, 1, 45, 6, 29],
    [21, 16, 46, 31, 66, 43, 18],
    [4, 17, 41, 67, 63, 32, 5],
    [15, 60, 75, 71, 79, 23, 42],
    [3, 10, 39, 30, 27, 28, 81] ]

def layers73 : List (List ℕ) :=
  [ [49, 74, 55, 59, 54, 20, 13],
    [23, 70, 0, 19, 11, 53, 2],
    [7, 40, 56, 84, 52, 62, 25],
    [33, 65, 50, 78, 83, 38, 51] ]

def layers77 : List (List ℕ) :=
  [ [48, 85, 26, 82, 47, 24, 72],
    [68, 76, 34, 86, 12, 36, 16],
    [35, 8, 22, 37, 61, 57, 14] ]

end PEqualNP.Outside.L_lib_27978

theorem PEqualNP.Outside.L_lib_27978 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 40), (0, 59), (0, 74), (0, 84), (1, 45), (1, 46), (1, 58), (1, 66), (2, 7), (2, 20), (2, 49), (2, 62), (3, 42), (3, 60), (3, 64), (4, 16), (4, 18), (4, 42), (4, 60), (5, 15), (5, 21), (5, 23), (5, 43), (6, 18), (6, 29), (6, 45), (6, 61), (6, 66), (7, 41), (7, 51), (7, 65), (7, 70), (8, 34), (8, 68), (8, 77), (9, 49), (9, 75), (10, 15), (10, 64), (10, 75), (11, 20), (11, 59), (11, 62), (11, 84), (12, 24), (12, 37), (12, 57), (12, 82), (13, 20), (13, 23), (13, 49), (13, 53), (14, 36), (14, 68), (14, 77), (15, 17), (15, 81), (16, 24), (16, 35), (16, 44), (16, 48), (16, 58), (17, 21), (17, 46), (17, 75), (18, 32), (18, 44), (19, 52), (19, 54), (19, 55), (19, 56), (20, 54), (21, 29), (21, 69), (22, 76), (22, 77), (22, 86), (23, 27), (23, 40), (23, 74), (23, 81), (24, 47), (24, 72), (25, 33), (25, 38), (25, 53), (25, 63), (26, 76), (26, 82), (26, 85), (26, 86), (27, 64), (27, 71), (28, 42), (28, 64), (28, 79), (29, 43), (29, 44), (29, 49), (30, 64), (30, 75), (30, 79), (31, 41), (31, 45), (31, 58), (31, 63), (32, 42), (32, 66), (32, 79), (33, 40), (33, 73), (34, 37), (34, 82), (34, 85), (35, 76), (35, 77), (36, 47), (36, 61), (36, 72), (37, 77), (38, 52), (38, 73), (39, 60), (39, 64), (39, 71), (40, 50), (41, 57), (41, 60), (41, 71), (43, 45), (43, 63), (44, 69), (46, 67), (46, 69), (47, 82), (47, 86), (48, 72), (48, 76), (48, 85), (49, 68), (49, 70), (49, 74), (50, 73), (50, 84), (51, 62), (51, 73), (52, 53), (52, 78), (53, 54), (54, 59), (54, 64), (55, 59), (55, 70), (55, 74), (55, 80), (56, 65), (56, 70), (56, 78), (56, 83), (57, 77), (58, 69), (61, 77), (61, 86), (62, 83), (63, 71), (63, 80), (64, 81), (65, 73), (66, 67), (67, 75), (67, 79), (68, 72), (68, 85), (73, 78), (73, 83), (83, 84)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, hcol⟩
  have h25_63 : col 25 ≠ col 63 :=
    PEqualNP.Outside.L_lib_27978.col_ne_of_adj hcol (by subst hE; rfl)
  have h41_57 : col 41 ≠ col 57 :=
    PEqualNP.Outside.L_lib_27978.col_ne_of_adj hcol (by subst hE; rfl)
  have hchk73 : PEqualNP.Outside.L_lib_27978.checkLayered ((23, 25) :: E) 4
      PEqualNP.Outside.L_lib_27978.layers73 73 = true := by subst hE; rfl
  have hchk77 : PEqualNP.Outside.L_lib_27978.checkLayered ((16, 57) :: E) 3
      PEqualNP.Outside.L_lib_27978.layers77 77 = true := by subst hE; rfl
  have hchk64 : PEqualNP.Outside.L_lib_27978.checkLayered ((16, 41) :: (23, 63) :: E) 5
      PEqualNP.Outside.L_lib_27978.layers64 64 = true := by subst hE; rfl
  by_cases h23_25 : col 23 = col 25
  · have h23_63 : col 23 ≠ col 63 := fun h => h25_63 (h23_25.symm.trans h)
    by_cases h16_57 : col 16 = col 57
    · have h16_41 : col 16 ≠ col 41 := fun h => h41_57 (h.symm.trans h16_57)
      have hcol64 : ∀ e ∈ (16, 41) :: (23, 63) :: E, col e.1 ≠ col e.2 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h16_41
        · rcases List.mem_cons.mp he with rfl | he
          · exact h23_63
          · exact hcol e he
      exact PEqualNP.Outside.L_lib_27978.layered_absurd_of_check ((16, 41) :: (23, 63) :: E) 5
        PEqualNP.Outside.L_lib_27978.layers64 64 (by decide) hchk64 col hcol64
    · have hcol77 : ∀ e ∈ (16, 57) :: E, col e.1 ≠ col e.2 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h16_57
        · exact hcol e he
      exact PEqualNP.Outside.L_lib_27978.layered_absurd_of_check ((16, 57) :: E) 3
        PEqualNP.Outside.L_lib_27978.layers77 77 (by decide) hchk77 col hcol77
  · have hcol73 : ∀ e ∈ (23, 25) :: E, col e.1 ≠ col e.2 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact h23_25
      · exact hcol e he
    exact PEqualNP.Outside.L_lib_27978.layered_absurd_of_check ((23, 25) :: E) 4
      PEqualNP.Outside.L_lib_27978.layers73 73 (by decide) hchk73 col hcol73
