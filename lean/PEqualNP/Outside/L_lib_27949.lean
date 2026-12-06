import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27949

abbrev Row := Fin 9 → Fin 3

def forward (a b : Fin 3) : ℤ := if a + 1 = b then 1 else 0
def step (a b : Fin 3) := 2 * forward a b - 1
def span (a b : Fin 3) : ℤ := if a = b then 0 else -2 * step a b

private theorem twoSteps : ∀ a b c : Fin 3, a ≠ b → b ≠ c →
    span a c = step a b + step b c := by decide +kernel

def wind (a : Row) : ℤ := ∑ i, span (a i) (a ((i+1)+1))
def across (a b : Row) : ℤ := ∑ i, step (a i) (b (i+1))

private theorem splitWind (a b : Row) (h : ∀ i, a i ≠ b (i+1))
    (k : ∀ i, b i ≠ a (i+1)) : wind a = across a b + across b a := by
  unfold wind across
  simp_rw [fun i => twoSteps _ _ _ (h i) (k (i+1))]
  rw [Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.addRight (1 : Fin 9))
    (fun i => step (b i) (a (i+1))))

private theorem transfer (a b : Row) (h : ∀ i, a i ≠ b (i+1))
    (k : ∀ i, b i ≠ a (i+1)) : wind a = wind b := by
  rw [splitWind a b h k, splitWind b a k h, add_comm]

def large : Fin 6 → Fin 9 → ℕ :=
  ![![9,77,50,45,70,62,68,64,78], ![67,33,13,55,75,74,51,12,29],
    ![60,44,56,10,27,58,40,14,81], ![19,20,80,61,65,63,11,52,30],
    ![53,79,4,0,5,48,21,39,38], ![23,3,47,34,15,43,25,54,76]]

def small : Fin 3 → Fin 9 → ℕ :=
  ![![2,32,17,59,49,22,66,16,58], ![73,18,71,31,57,24,28,72,42],
    ![7,69,6,41,36,26,8,35,1]]

private theorem obstruct {n : ℕ} (v : Fin (n+1) → Fin 9 → ℕ) (z : ℕ)
    (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) (hc : ∀ e ∈ E, col e.1 ≠ col e.2)
    (base : ∀ i, (min (v 0 i) (v 0 (i+1)), max (v 0 i) (v 0 (i+1))) ∈ E)
    (links : ∀ (j : Fin n) (i : Fin 9),
      (min (v j.castSucc i) (v j.succ (i+1)), max (v j.castSucc i) (v j.succ (i+1))) ∈ E ∧
      (min (v j.succ i) (v j.castSucc (i+1)), max (v j.succ i) (v j.castSucc (i+1))) ∈ E)
    (cap : ∀ i, (min (v (Fin.last n) i) z, max (v (Fin.last n) i) z) ∈ E) : False := by
  have proper {a b : ℕ} (h : (min a b, max a b) ∈ E) : col a ≠ col b := by
    by_cases hab : a ≤ b
    · exact hc (a,b) (by simpa [min_eq_left hab, max_eq_right hab] using h)
    · have hba := le_of_not_ge hab
      exact (hc (b,a) (by simpa [min_eq_right hba, max_eq_left hba] using h)).symm
  let row (j : Fin (n+1)) := col ∘ v j
  have same (j : Fin (n+1)) : wind (row 0) = wind (row j) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (transfer _ _ (fun i => proper (links j i).1)
        (fun i => proper (links j i).2))
  have hz : wind (row 0) = 0 := calc
    _ = wind (row (Fin.last n)) := same _
    _ = wind (fun _ => col z) := transfer _ _ (fun i => proper (cap i))
      (fun i => (proper (cap (i+1))).symm)
    _ = 0 := by simp [wind, span]
  have hb (i : Fin 9) : row 0 i ≠ row 0 (i+1) := proper (base i)
  rw [splitWind _ _ hb hb] at hz
  simp only [across, step,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hz
  omega

end PEqualNP.Outside.L_lib_27949

open PEqualNP.Outside.L_lib_27949

theorem PEqualNP.Outside.L_lib_27949 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 15), (0, 47), (0, 65), (0, 80), (1, 37), (1, 72), (1, 73), (2, 18), (2, 32), (2, 42), (2, 58), (3, 4), (3, 46), (3, 53), (4, 20), (4, 34), (4, 61), (5, 34), (5, 43), (5, 61), (5, 63), (6, 18), (6, 31), (6, 37), (7, 18), (7, 37), (7, 42), (8, 24), (8, 37), (8, 72), (9, 29), (9, 33), (9, 77), (9, 78), (10, 13), (10, 65), (10, 75), (10, 80), (11, 14), (11, 39), (11, 48), (11, 58), (12, 40), (12, 68), (12, 78), (12, 81), (13, 44), (13, 45), (13, 77), (14, 29), (14, 30), (14, 51), (15, 46), (15, 48), (16, 28), (16, 42), (16, 58), (16, 66), (17, 18), (17, 31), (17, 32), (17, 59), (19, 38), (19, 44), (19, 79), (19, 81), (20, 53), (20, 56), (20, 60), (21, 43), (21, 52), (21, 54), (21, 63), (22, 28), (22, 49), (22, 57), (22, 66), (23, 38), (23, 46), (23, 79), (24, 36), (24, 49), (24, 66), (25, 39), (25, 46), (25, 48), (26, 28), (26, 37), (26, 57), (27, 55), (27, 61), (27, 63), (27, 74), (28, 35), (29, 60), (29, 64), (30, 39), (30, 53), (30, 60), (31, 36), (31, 49), (32, 71), (32, 73), (33, 50), (33, 56), (33, 60), (34, 46), (35, 37), (35, 42), (36, 37), (37, 41), (37, 69), (38, 52), (38, 54), (39, 76), (40, 52), (40, 63), (40, 74), (41, 57), (41, 71), (43, 46), (44, 67), (44, 80), (45, 50), (45, 70), (45, 75), (46, 47), (46, 54), (46, 76), (47, 79), (48, 65), (49, 59), (50, 55), (50, 77), (51, 62), (51, 64), (51, 72), (52, 81), (53, 76), (55, 56), (55, 70), (56, 61), (57, 59), (58, 65), (58, 73), (58, 75), (59, 71), (62, 68), (62, 70), (62, 75), (64, 68), (64, 78), (66, 72), (67, 77), (67, 78), (67, 81), (68, 74), (69, 71), (69, 73), (70, 74), (79, 80)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, hc⟩
  by_cases h : col 51 = col 58
  · have diff : col 58 ≠ col 72 := h ▸ hc (51,72) (by decide +kernel)
    apply obstruct small 37 ((58,72) :: _) col (List.forall_mem_cons.mpr ⟨diff, hc⟩)
    all_goals decide +kernel
  · apply obstruct large 46 ((51,58) :: _) col (List.forall_mem_cons.mpr ⟨h, hc⟩)
    all_goals decide +kernel
