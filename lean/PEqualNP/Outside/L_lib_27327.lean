import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27327

def step (x y : Fin 3) : Int :=
  if (x.val + 1) % 3 = y.val then 1 else -1

lemma step_symm (x y : Fin 3) (h : x ≠ y) : step x y + step y x = 0 := by
  revert x y h; decide

lemma step_diamond (x y z w : Fin 3) (hxy : x ≠ y) (hyz : y ≠ z) (hxw : x ≠ w) (hwz : w ≠ z) :
    step x y + step y z = step x w + step w z := by
  revert x y z w hxy hyz hxw hwz; decide

lemma step_mod2 (x y : Fin 3) : step x y % 2 = 1 := by
  revert x y; decide

lemma odd7_zero (s0 s1 s2 s3 s4 s5 s6 : Int)
    (hsum : 2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6) = 0)
    (p0 : s0 % 2 = 1) (p1 : s1 % 2 = 1) (p2 : s2 % 2 = 1) (p3 : s3 % 2 = 1)
    (p4 : s4 % 2 = 1) (p5 : s5 % 2 = 1) (p6 : s6 % 2 = 1) : False := by
  omega

lemma layered7_3_contra (col : ℕ → Fin 3)
    (a b c : Fin 7 → ℕ) (ap : ℕ)
    (ha : ∀ i : Fin 7, col (a i) ≠ col (a (i + 1)))
    (hba1 : ∀ i : Fin 7, col (b i) ≠ col (a (i - 1)))
    (hba2 : ∀ i : Fin 7, col (b i) ≠ col (a (i + 1)))
    (hcb1 : ∀ i : Fin 7, col (c i) ≠ col (b (i - 1)))
    (hcb2 : ∀ i : Fin 7, col (c i) ≠ col (b (i + 1)))
    (hap : ∀ i : Fin 7, col ap ≠ col (c i)) : False := by
  have h1 : ∀ i : Fin 7,
      step (col (a (i - 1))) (col (b i)) + step (col (b i)) (col (a (i + 1))) =
      step (col (a (i - 1))) (col (a i)) + step (col (a i)) (col (a (i + 1))) := by
    intro i
    have hprev : col (a (i - 1)) ≠ col (a i) := by simpa using ha (i - 1)
    exact step_diamond _ _ _ _ (hba1 i).symm (hba2 i) hprev (ha i)
  have h2 : ∀ i : Fin 7,
      step (col (b (i - 1))) (col (c i)) + step (col (c i)) (col (b (i + 1))) =
      step (col (b (i - 1))) (col (a i)) + step (col (a i)) (col (b (i + 1))) := by
    intro i
    have h1' : col (b (i - 1)) ≠ col (a i) := by simpa using hba2 (i - 1)
    have h2' : col (a i) ≠ col (b (i + 1)) := by simpa using (hba1 (i + 1)).symm
    exact step_diamond _ _ _ _ (hcb1 i).symm (hcb2 i) h1' h2'
  have h3 : ∀ i : Fin 7,
      step (col (c (i - 1))) (col (b i)) + step (col (b i)) (col (c (i + 1))) =
      step (col (c (i - 1))) (col ap) + step (col ap) (col (c (i + 1))) := by
    intro i
    have h1' : col (c (i - 1)) ≠ col (b i) := by simpa using hcb2 (i - 1)
    have h2' : col (b i) ≠ col (c (i + 1)) := by simpa using (hcb1 (i + 1)).symm
    exact step_diamond _ _ _ _ h1' h2' (hap (i - 1)).symm (hap (i + 1))
  have hs1 : ∀ i : Fin 7, step (col (a (i - 1))) (col (b i)) + step (col (b i)) (col (a (i - 1))) = 0 :=
    fun i => step_symm _ _ (hba1 i).symm
  have hs2 : ∀ i : Fin 7, step (col (b i)) (col (a (i + 1))) + step (col (a (i + 1))) (col (b i)) = 0 :=
    fun i => step_symm _ _ (hba2 i)
  have hs3 : ∀ i : Fin 7, step (col (b (i - 1))) (col (c i)) + step (col (c i)) (col (b (i - 1))) = 0 :=
    fun i => step_symm _ _ (hcb1 i).symm
  have hs4 : ∀ i : Fin 7, step (col (c i)) (col (b (i + 1))) + step (col (b (i + 1))) (col (c i)) = 0 :=
    fun i => step_symm _ _ (hcb2 i)
  have hs5 : ∀ i : Fin 7, step (col (c i)) (col ap) + step (col ap) (col (c i)) = 0 :=
    fun i => step_symm _ _ (hap i).symm
  have sum1 : (∑ i : Fin 7, (step (col (a (i - 1))) (col (b i)) + step (col (b i)) (col (a (i + 1))))) =
      2 * (∑ i : Fin 7, step (col (a i)) (col (a (i + 1)))) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h1 i)
    simp only [Fin.sum_univ_seven, Fin.reduceAdd, Fin.reduceSub] at h ⊢
    omega
  have sum2 : (∑ i : Fin 7, (step (col (b (i - 1))) (col (c i)) + step (col (c i)) (col (b (i + 1))))) =
      (∑ i : Fin 7, (step (col (a (i - 1))) (col (b i)) + step (col (b i)) (col (a (i + 1))))) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h2 i)
    simp only [Fin.sum_univ_seven, Fin.reduceAdd, Fin.reduceSub] at h ⊢
    omega
  have sum3 : (∑ i : Fin 7, (step (col (b (i - 1))) (col (c i)) + step (col (c i)) (col (b (i + 1))))) = 0 := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h3 i)
    have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hs3 i)
    have u := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hs4 i)
    have v := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hs5 i)
    simp only [Fin.sum_univ_seven, Fin.reduceAdd, Fin.reduceSub] at h t u v ⊢
    omega
  have hsum : 2 * (step (col (a 0)) (col (a 1)) + step (col (a 1)) (col (a 2)) +
      step (col (a 2)) (col (a 3)) + step (col (a 3)) (col (a 4)) +
      step (col (a 4)) (col (a 5)) + step (col (a 5)) (col (a 6)) +
      step (col (a 6)) (col (a 0))) = 0 := by
    have h0 : 2 * (∑ i : Fin 7, step (col (a i)) (col (a (i + 1)))) = 0 := by omega
    simp only [Fin.sum_univ_seven, Fin.reduceAdd] at h0
    omega
  exact odd7_zero _ _ _ _ _ _ _ hsum
    (step_mod2 _ _) (step_mod2 _ _) (step_mod2 _ _) (step_mod2 _ _)
    (step_mod2 _ _) (step_mod2 _ _) (step_mod2 _ _)

def L1 : Fin 7 → ℕ
  | 0 => 5 | 1 => 25 | 2 => 22 | 3 => 15 | 4 => 7 | 5 => 16 | 6 => 23

def L2 : Fin 7 → ℕ
  | 0 => 3 | 1 => 9 | 2 => 20 | 3 => 6 | 4 => 0 | 5 => 2 | 6 => 13

def L3 : Fin 7 → ℕ
  | 0 => 26 | 1 => 17 | 2 => 18 | 3 => 1 | 4 => 10 | 5 => 19 | 6 => 4

end PEqualNP.Outside.L_lib_27327

theorem PEqualNP.Outside.L_lib_27327 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 15), (0, 16), (0, 19), (1, 20), (1, 21), (2, 4), (2, 7), (2, 10), (2, 23), (3, 4), (3, 17), (3, 23), (3, 25), (4, 21), (5, 9), (5, 13), (5, 23), (5, 25), (6, 7), (6, 10), (6, 18), (6, 22), (7, 15), (7, 16), (8, 11), (8, 19), (8, 24), (9, 18), (9, 22), (9, 26), (10, 21), (11, 12), (11, 14), (12, 14), (12, 24), (12, 27), (13, 16), (13, 26), (13, 27), (14, 19), (14, 27), (15, 20), (15, 22), (16, 23), (17, 20), (17, 21), (18, 21), (19, 21), (20, 25), (21, 26), (22, 25), (24, 27)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E hE ⟨col, hcol⟩
  have he : ∀ u v, (u, v) ∈ E ∨ (v, u) ∈ E → col u ≠ col v := by
    rintro u v (h | h)
    · exact hcol (u, v) h
    · exact (hcol (v, u) h).symm
  have h19_27 : col 19 = col 27 := by
    have h11_12 := he 11 12 (by rw [hE]; decide)
    have h11_14 := he 11 14 (by rw [hE]; decide)
    have h12_14 := he 12 14 (by rw [hE]; decide)
    have h12_27 := he 12 27 (by rw [hE]; decide)
    have h14_27 := he 14 27 (by rw [hE]; decide)
    have h12_24 := he 12 24 (by rw [hE]; decide)
    have h24_27 := he 24 27 (by rw [hE]; decide)
    have h8_11 := he 8 11 (by rw [hE]; decide)
    have h8_24 := he 8 24 (by rw [hE]; decide)
    have h8_19 := he 8 19 (by rw [hE]; decide)
    have h14_19 := he 14 19 (by rw [hE]; decide)
    omega
  have h19_13 : col 19 ≠ col 13 := by
    rw [h19_27]
    exact he 27 13 (by rw [hE]; decide)
  exact PEqualNP.Outside.L_lib_27327.layered7_3_contra col
    PEqualNP.Outside.L_lib_27327.L1 PEqualNP.Outside.L_lib_27327.L2 PEqualNP.Outside.L_lib_27327.L3 21
    (fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide))
    (fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide))
    (fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide))
    (fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide))
    (fun i => by fin_cases i <;> first | exact h19_13 | exact he _ _ (by rw [hE]; decide))
    (fun i => by fin_cases i <;> exact he _ _ (by rw [hE]; decide))
