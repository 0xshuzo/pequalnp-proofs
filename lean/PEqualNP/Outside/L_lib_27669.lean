import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27669

def step (x y : Fin 3) : Int :=
  if (x.val + 1) % 3 = y.val then 1 else -1

lemma step_symm (x y : Fin 3) (h : x ≠ y) : step x y + step y x = 0 := by
  revert x y h; decide

lemma step_diamond (x y z w : Fin 3) (hxy : x ≠ y) (hyz : y ≠ z) (hxw : x ≠ w) (hwz : w ≠ z) :
    step x y + step y z = step x w + step w z := by
  revert x y z w hxy hyz hxw hwz; decide

lemma step_mod2 (x y : Fin 3) : step x y % 2 = 1 := by
  revert x y; decide

lemma sum_mod2 : ∀ {n : ℕ} (f : Fin n → Int), (∀ i, f i % 2 = 1) →
    (∑ i : Fin n, f i) % 2 = (n : Int) % 2
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    have ih := sum_mod2 (fun i : Fin n => f i.succ) (fun i => hf i.succ)
    have h0 := hf 0
    omega

def layerSum {c : ℕ} [NeZero c] (col : ℕ → Fin 3) (x y : Fin c → ℕ) : Int :=
  ∑ i : Fin c, (step (col (x (i - 1))) (col (y i)) + step (col (y i)) (col (x (i + 1))))

lemma sum_shift_add {c : ℕ} [NeZero c] (f : Fin c → Int) (k : Fin c) :
    ∑ i : Fin c, f (i + k) = ∑ i : Fin c, f i :=
  Equiv.sum_comp (Equiv.addRight k) f

lemma sum_shift_sub {c : ℕ} [NeZero c] (f : Fin c → Int) (k : Fin c) :
    ∑ i : Fin c, f (i - k) = ∑ i : Fin c, f i :=
  Equiv.sum_comp (Equiv.subRight k) f

lemma layerSum_base {c : ℕ} [NeZero c] (col : ℕ → Fin 3) (a b : Fin c → ℕ)
    (ha : ∀ i : Fin c, col (a i) ≠ col (a (i + 1)))
    (hb1 : ∀ i : Fin c, col (b i) ≠ col (a (i - 1)))
    (hb2 : ∀ i : Fin c, col (b i) ≠ col (a (i + 1))) :
    layerSum col a b = 2 * ∑ i : Fin c, step (col (a i)) (col (a (i + 1))) := by
  unfold layerSum
  have hcongr : ∑ i : Fin c, (step (col (a (i - 1))) (col (b i)) + step (col (b i)) (col (a (i + 1)))) =
      ∑ i : Fin c, (step (col (a (i - 1))) (col (a i)) + step (col (a i)) (col (a (i + 1)))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprev : col (a (i - 1)) ≠ col (a i) := by simpa using ha (i - 1)
    exact step_diamond _ _ _ _ (hb1 i).symm (hb2 i) hprev (ha i)
  rw [hcongr, Finset.sum_add_distrib]
  have hshift : ∑ i : Fin c, step (col (a (i - 1))) (col (a i)) =
      ∑ i : Fin c, step (col (a i)) (col (a (i + 1))) := by
    have h := sum_shift_add (fun i : Fin c => step (col (a (i - 1))) (col (a i))) 1
    simpa using h.symm
  rw [hshift]
  omega

lemma layerSum_step {c : ℕ} [NeZero c] (col : ℕ → Fin 3) (a b d : Fin c → ℕ)
    (hb1 : ∀ i : Fin c, col (b i) ≠ col (a (i - 1)))
    (hb2 : ∀ i : Fin c, col (b i) ≠ col (a (i + 1)))
    (hd1 : ∀ i : Fin c, col (d i) ≠ col (b (i - 1)))
    (hd2 : ∀ i : Fin c, col (d i) ≠ col (b (i + 1))) :
    layerSum col b d = layerSum col a b := by
  unfold layerSum
  have hcongr : ∑ i : Fin c, (step (col (b (i - 1))) (col (d i)) + step (col (d i)) (col (b (i + 1)))) =
      ∑ i : Fin c, (step (col (b (i - 1))) (col (a i)) + step (col (a i)) (col (b (i + 1)))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : col (b (i - 1)) ≠ col (a i) := by simpa using hb2 (i - 1)
    have h2 : col (a i) ≠ col (b (i + 1)) := by simpa using (hb1 (i + 1)).symm
    exact step_diamond _ _ _ _ (hd1 i).symm (hd2 i) h1 h2
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin c, step (col (b (i - 1))) (col (a i)) =
      ∑ i : Fin c, step (col (b i)) (col (a (i + 1))) := by
    have h := sum_shift_add (fun i : Fin c => step (col (b (i - 1))) (col (a i))) 1
    simpa using h.symm
  have h2 : ∑ i : Fin c, step (col (a i)) (col (b (i + 1))) =
      ∑ i : Fin c, step (col (a (i - 1))) (col (b i)) := by
    have h := sum_shift_sub (fun i : Fin c => step (col (a i)) (col (b (i + 1)))) 1
    simpa using h.symm
  rw [h1, h2, add_comm]

lemma layerSum_apex {c : ℕ} [NeZero c] (col : ℕ → Fin 3) (b d : Fin c → ℕ) (ap : ℕ)
    (hd1 : ∀ i : Fin c, col (d i) ≠ col (b (i - 1)))
    (hd2 : ∀ i : Fin c, col (d i) ≠ col (b (i + 1)))
    (hap : ∀ i : Fin c, col ap ≠ col (d i)) :
    layerSum col b d = 0 := by
  have htop : ∑ i : Fin c, (step (col (d (i - 1))) (col (b i)) + step (col (b i)) (col (d (i + 1)))) = 0 := by
    have hcongr : ∑ i : Fin c, (step (col (d (i - 1))) (col (b i)) + step (col (b i)) (col (d (i + 1)))) =
        ∑ i : Fin c, (step (col (d (i - 1))) (col ap) + step (col ap) (col (d (i + 1)))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : col (d (i - 1)) ≠ col (b i) := by simpa using hd2 (i - 1)
      have h2 : col (b i) ≠ col (d (i + 1)) := by simpa using (hd1 (i + 1)).symm
      exact step_diamond _ _ _ _ h1 h2 (hap (i - 1)).symm (hap (i + 1))
    rw [hcongr, Finset.sum_add_distrib]
    have h1 := sum_shift_sub (fun i : Fin c => step (col (d i)) (col ap)) 1
    have h2 := sum_shift_add (fun i : Fin c => step (col ap) (col (d i))) 1
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => step_symm _ _ (hap i).symm
  have heq : layerSum col b d =
      ∑ i : Fin c, (step (col (d (i - 1))) (col (b i)) + step (col (b i)) (col (d (i + 1)))) := by
    unfold layerSum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin c, step (col (d (i - 1))) (col (b i)) =
        ∑ i : Fin c, step (col (d i)) (col (b (i + 1))) := by
      have h := sum_shift_add (fun i : Fin c => step (col (d (i - 1))) (col (b i))) 1
      simpa using h.symm
    have h2 : ∑ i : Fin c, step (col (b i)) (col (d (i + 1))) =
        ∑ i : Fin c, step (col (b (i - 1))) (col (d i)) := by
      have h := sum_shift_sub (fun i : Fin c => step (col (b i)) (col (d (i + 1)))) 1
      simpa using h.symm
    rw [h1, h2, add_comm]
  rw [heq, htop]

def L1 : Fin 11 → ℕ
  | 0 => 47 | 1 => 52 | 2 => 11 | 3 => 36 | 4 => 19 | 5 => 3 | 6 => 26 | 7 => 17 | 8 => 20 | 9 => 24 | 10 => 35

def L2 : Fin 11 → ℕ
  | 0 => 29 | 1 => 49 | 2 => 43 | 3 => 4 | 4 => 2 | 5 => 41 | 6 => 0 | 7 => 40 | 8 => 23 | 9 => 55 | 10 => 34

def L3 : Fin 11 → ℕ
  | 0 => 25 | 1 => 30 | 2 => 39 | 3 => 12 | 4 => 14 | 5 => 51 | 6 => 18 | 7 => 42 | 8 => 50 | 9 => 5 | 10 => 10

def L4 : Fin 11 → ℕ
  | 0 => 37 | 1 => 9 | 2 => 16 | 3 => 15 | 4 => 31 | 5 => 1 | 6 => 33 | 7 => 44 | 8 => 38 | 9 => 45 | 10 => 28

def L5 : Fin 11 → ℕ
  | 0 => 6 | 1 => 8 | 2 => 53 | 3 => 27 | 4 => 21 | 5 => 7 | 6 => 48 | 7 => 46 | 8 => 22 | 9 => 54 | 10 => 32

end PEqualNP.Outside.L_lib_27669

theorem PEqualNP.Outside.L_lib_27669 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 17), (0, 42), (0, 51), (1, 14), (1, 18), (1, 21), (1, 48), (1, 52), (2, 3), (2, 12), (2, 36), (2, 51), (3, 19), (3, 22), (3, 26), (4, 8), (4, 11), (4, 14), (4, 19), (4, 39), (4, 42), (5, 23), (5, 28), (5, 34), (5, 38), (6, 9), (6, 13), (6, 28), (6, 40), (6, 44), (7, 13), (7, 16), (7, 31), (7, 33), (8, 13), (8, 16), (8, 37), (9, 25), (9, 39), (9, 53), (10, 29), (10, 37), (10, 40), (10, 45), (10, 55), (11, 36), (11, 49), (11, 52), (12, 16), (12, 31), (12, 43), (13, 21), (13, 22), (13, 27), (13, 32), (13, 46), (13, 48), (13, 53), (13, 54), (14, 15), (14, 41), (15, 21), (15, 39), (15, 53), (16, 27), (16, 30), (17, 20), (17, 23), (17, 26), (18, 19), (18, 40), (18, 41), (18, 44), (19, 36), (19, 41), (20, 24), (20, 40), (20, 55), (22, 44), (22, 45), (22, 46), (23, 24), (23, 33), (23, 42), (24, 34), (24, 35), (25, 28), (25, 34), (25, 49), (26, 40), (26, 41), (27, 31), (28, 54), (29, 30), (29, 35), (29, 52), (30, 37), (30, 43), (31, 38), (31, 51), (32, 35), (32, 37), (32, 45), (33, 42), (33, 46), (33, 51), (34, 47), (35, 47), (35, 55), (36, 43), (37, 44), (38, 42), (38, 46), (38, 54), (39, 49), (40, 50), (43, 52), (44, 48), (44, 50), (45, 50), (47, 49), (47, 52), (50, 55)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E hE ⟨col, hcol⟩
  have he : ∀ u v, (u, v) ∈ E ∨ (v, u) ∈ E → col u ≠ col v := by
    rintro u v (h | h)
    · exact hcol (u, v) h
    · exact (hcol (v, u) h).symm
  have h1 : ∀ i : Fin 11, col (PEqualNP.Outside.L_lib_27669.L1 i) ≠ col (PEqualNP.Outside.L_lib_27669.L1 (i + 1)) :=
    fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide)
  have h2a : ∀ i : Fin 11, col (PEqualNP.Outside.L_lib_27669.L2 i) ≠ col (PEqualNP.Outside.L_lib_27669.L1 (i - 1)) :=
    fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide)
  have h2b : ∀ i : Fin 11, col (PEqualNP.Outside.L_lib_27669.L2 i) ≠ col (PEqualNP.Outside.L_lib_27669.L1 (i + 1)) :=
    fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide)
  have h3a : ∀ i : Fin 11, col (PEqualNP.Outside.L_lib_27669.L3 i) ≠ col (PEqualNP.Outside.L_lib_27669.L2 (i - 1)) :=
    fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide)
  have h3b : ∀ i : Fin 11, col (PEqualNP.Outside.L_lib_27669.L3 i) ≠ col (PEqualNP.Outside.L_lib_27669.L2 (i + 1)) :=
    fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide)
  have h4a : ∀ i : Fin 11, col (PEqualNP.Outside.L_lib_27669.L4 i) ≠ col (PEqualNP.Outside.L_lib_27669.L3 (i - 1)) :=
    fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide)
  have h4b : ∀ i : Fin 11, col (PEqualNP.Outside.L_lib_27669.L4 i) ≠ col (PEqualNP.Outside.L_lib_27669.L3 (i + 1)) :=
    fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide)
  have h5a : ∀ i : Fin 11, col (PEqualNP.Outside.L_lib_27669.L5 i) ≠ col (PEqualNP.Outside.L_lib_27669.L4 (i - 1)) :=
    fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide)
  have h5b : ∀ i : Fin 11, col (PEqualNP.Outside.L_lib_27669.L5 i) ≠ col (PEqualNP.Outside.L_lib_27669.L4 (i + 1)) :=
    fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide)
  have hap : ∀ i : Fin 11, col 13 ≠ col (PEqualNP.Outside.L_lib_27669.L5 i) :=
    fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide)
  have hb := PEqualNP.Outside.L_lib_27669.layerSum_base col _ _ h1 h2a h2b
  have hs1 := PEqualNP.Outside.L_lib_27669.layerSum_step col _ _ _ h2a h2b h3a h3b
  have hs2 := PEqualNP.Outside.L_lib_27669.layerSum_step col _ _ _ h3a h3b h4a h4b
  have hs3 := PEqualNP.Outside.L_lib_27669.layerSum_step col _ _ _ h4a h4b h5a h5b
  have ha := PEqualNP.Outside.L_lib_27669.layerSum_apex col _ _ 13 h5a h5b hap
  have hodd := PEqualNP.Outside.L_lib_27669.sum_mod2
    (fun i : Fin 11 => PEqualNP.Outside.L_lib_27669.step (col (PEqualNP.Outside.L_lib_27669.L1 i))
      (col (PEqualNP.Outside.L_lib_27669.L1 (i + 1))))
    (fun i => PEqualNP.Outside.L_lib_27669.step_mod2 _ _)
  omega
