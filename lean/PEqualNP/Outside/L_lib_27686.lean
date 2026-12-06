import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27686

abbrev Row := Fin 11 → Fin 3

def up (a b : Fin 3) : ℤ := if (a.val + 1) % 3 = b.val then 1 else 0

def step (a b : Fin 3) := 2 * up a b - 1

def span (a b : Fin 3) : ℤ := if a = b then 0 else -2 * step a b

private theorem twoSteps : ∀ a b c : Fin 3, a ≠ b → b ≠ c →
    span a c = step a b + step b c := by decide +kernel

def wind (a : Row) : ℤ := ∑ i, span (a i) (a ((i+1)+1))

def across (a b : Row) : ℤ := ∑ i, step (a i) (b (i+1))

private theorem shift (f : Fin 11 → ℤ) : (∑ i, f (i+1)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin 11)) f

private theorem splitWind (a b : Row) (h : ∀ i, a i ≠ b (i+1))
    (k : ∀ i, b i ≠ a (i+1)) : wind a = across a b + across b a := by
  unfold wind across
  simp_rw [fun i => twoSteps _ _ _ (h i) (k (i+1))]
  rw [Finset.sum_add_distrib, shift (fun i => step (b i) (a (i+1)))]

private theorem transfer (a b : Row) (h : ∀ i, a i ≠ b (i+1))
    (k : ∀ i, b i ≠ a (i+1)) : wind a = wind b := by
  rw [splitWind a b h k, splitWind b a k h, add_comm]

private theorem bottom (a : Row) (h : ∀ i, a i ≠ a (i+1)) : wind a ≠ 0 := by
  rw [splitWind a a h h]
  unfold across step
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

def vertex : Fin 5 → Fin 11 → ℕ :=
  ![![6,16,31,40,26,57,36,19,9,43,18],
    ![17,55,21,14,53,38,28,7,25,47,0],
    ![50,23,51,45,22,56,2,42,8,52,49],
    ![29,3,4,32,48,24,41,13,15,1,5],
    ![11,54,37,27,35,34,10,46,12,30,39]]

end PEqualNP.Outside.L_lib_27686

open PEqualNP.Outside.L_lib_27686

theorem PEqualNP.Outside.L_lib_27686 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 43), (0, 50), (0, 52), (1, 8), (1, 12), (1, 39), (1, 49), (2, 7), (2, 13), (2, 24), (2, 38), (3, 11), (3, 37), (3, 50), (3, 51), (4, 23), (4, 27), (4, 45), (4, 54), (5, 11), (5, 30), (5, 50), (5, 52), (6, 16), (6, 18), (6, 55), (7, 8), (7, 9), (7, 36), (8, 13), (8, 47), (9, 19), (9, 43), (9, 47), (10, 13), (10, 24), (10, 44), (11, 20), (11, 33), (11, 44), (12, 13), (12, 44), (14, 22), (14, 26), (14, 31), (14, 51), (15, 30), (15, 42), (15, 46), (15, 52), (16, 17), (16, 21), (16, 31), (17, 18), (17, 23), (17, 49), (18, 43), (18, 47), (19, 25), (19, 28), (19, 36), (20, 33), (21, 23), (21, 40), (21, 45), (22, 24), (22, 32), (22, 38), (23, 29), (24, 35), (25, 42), (25, 43), (25, 52), (26, 38), (26, 40), (26, 57), (27, 44), (27, 48), (28, 42), (28, 56), (28, 57), (29, 39), (29, 49), (29, 54), (30, 44), (31, 40), (31, 55), (32, 35), (32, 37), (32, 51), (34, 41), (34, 44), (34, 48), (35, 44), (36, 38), (36, 57), (37, 44), (39, 44), (40, 53), (41, 42), (41, 46), (41, 56), (44, 46), (44, 54), (45, 48), (45, 53), (47, 49), (48, 56), (50, 55), (51, 55), (53, 56), (53, 57)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E he ⟨col, hc⟩
  let adj := fun a b : ℕ => (min a b, max a b) ∈ E
  have proper (a b : ℕ) (h : adj a b) : col a ≠ col b := by
    by_cases hab : a ≤ b
    · exact hc (a,b) (by simpa [adj, min_eq_left hab, max_eq_right hab] using h)
    · have hba := le_of_not_ge hab
      exact (hc (b,a) (by simpa [adj, min_eq_right hba, max_eq_left hba] using h)).symm
  have cert : (∀ i, adj (vertex 0 i) (vertex 0 (i+1))) ∧
      (∀ (j : Fin 4) (i : Fin 11),
        adj (vertex j.castSucc i) (vertex j.succ (i+1)) ∧
        adj (vertex j.succ i) (vertex j.castSucc (i+1))) ∧
      (∀ i, adj (vertex 4 i) 44) := by
    subst E
    decide +kernel
  let row := fun j i => col (vertex j i)
  have link (j : Fin 4) : wind (row j.castSucc) = wind (row j.succ) :=
    transfer _ _ (fun i => proper _ _ (cert.2.1 j i).1)
      (fun i => proper _ _ (cert.2.1 j i).2)
  have top : wind (row 4) = wind (fun _ => col 44) :=
    transfer _ _ (fun i => proper _ _ (cert.2.2 i))
      (fun i => (proper _ _ (cert.2.2 (i+1))).symm)
  apply bottom (row 0) (fun i => proper _ _ (cert.1 i))
  calc
    _ = wind (row 1) := link 0
    _ = wind (row 2) := link 1
    _ = wind (row 3) := link 2
    _ = wind (row 4) := link 3
    _ = wind (fun _ => col 44) := top
    _ = 0 := by simp [wind, span]
