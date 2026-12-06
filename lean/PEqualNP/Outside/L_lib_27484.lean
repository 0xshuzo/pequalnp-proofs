import PEqualNP.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

namespace PEqualNP.Outside.L_lib_27484

def step (a b : Fin 3) : ℤ :=
  if a = b then 0 else if b = a + 1 then 1 else -1

theorem through : ∀ a b c : Fin 3, a ≠ b → b ≠ c →
    step a b + step b c = -(step a c + step a c) := by decide +kernel

variable {n : ℕ} (s : Equiv.Perm (Fin n))

def along (a b : Fin n → Fin 3) : ℤ := ∑ i, step (a i) (b (s i))

def winding (a : Fin n → Fin 3) : ℤ := ∑ i, step (a i) (a (s (s i)))

theorem countSteps (a b : Fin n → Fin 3)
    (h : ∀ i, a i ≠ b (s i)) (k : ∀ i, b i ≠ a (s i)) :
    along s a b + along s b a = -(winding s a + winding s a) := by
  have q := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => through (a i) (b (s i)) (a (s (s i))) (h i) (k (s i)))
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at q
  rw [Equiv.sum_comp s (fun i => step (b i) (a (s i)))] at q
  exact q

theorem transfer (a b : Fin n → Fin 3)
    (h : ∀ i, a i ≠ b (s i)) (k : ∀ i, b i ≠ a (s i)) :
    winding s a = winding s b := by
  have p := countSteps s a b h k
  have q := countSteps s b a k h
  omega

theorem bottom (odd : Odd n) (a : Fin n → Fin 3) (h : ∀ i, a i ≠ a (s i)) :
    winding s a ≠ 0 := by
  have p := countSteps s a a h h
  have parity : ∀ x y : Fin 3, x ≠ y →
      step x y = 2 * (if y = x + 1 then (0 : ℤ) else -1) + 1 := by decide +kernel
  have q := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => parity (a i) (a (s i)) (h i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at q
  change along s a a = _ at q
  obtain ⟨t, ht⟩ := odd
  omega

theorem tower {m : ℕ} (odd : Odd n) (row : Fin (m+1) → Fin n → ℕ)
    (z : ℕ) (R : ℕ → ℕ → Prop)
    (base : ∀ i, R (row 0 i) (row 0 (s i)))
    (links : ∀ j : Fin m, ∀ i,
      R (row j.castSucc i) (row j.succ (s i)) ∧ R (row j.succ i) (row j.castSucc (s i)))
    (cap : ∀ i, R (row (Fin.last m) i) z)
    (col : ℕ → Fin 3) (proper : ∀ u v, R u v → col u ≠ col v) : False := by
  have nz (j : Fin (m+1)) : winding s (col ∘ row j) ≠ 0 := by
    induction j using Fin.induction with
    | zero => exact bottom s odd _ (fun i => proper _ _ (base i))
    | succ j ih =>
      rwa [← transfer s (col ∘ row j.castSucc) (col ∘ row j.succ)
        (fun i => proper _ _ (links j i).1) (fun i => proper _ _ (links j i).2)]
  apply nz (Fin.last m)
  rw [transfer s (col ∘ row (Fin.last m)) (fun _ => col z)
    (fun i => proper _ _ (cap i)) (fun i => (proper _ _ (cap (s i))).symm)]
  simp [winding, step]

def nine : Fin 3 → Fin 9 → ℕ :=
  ![![38,9,33,11,23,17,18,5,7], ![24,1,15,0,14,31,22,13,25],
    ![2,19,8,6,34,28,26,16,4]]

def three : Fin 4 → Fin 3 → ℕ :=
  ![![37,35,32], ![12,20,27], ![10,29,36], ![16,30,21]]

def joined (E : List (ℕ × ℕ)) (z u v : ℕ) : Prop :=
  (min u v, max u v) ∈ E ∨ (u = 16 ∧ v = z) ∨ (v = 16 ∧ u = z)

instance (E : List (ℕ × ℕ)) (z u v : ℕ) : Decidable (joined E z u v) := by
  unfold joined
  infer_instance

theorem properJoined {E : List (ℕ × ℕ)} {z : ℕ} {col : ℕ → Fin 3}
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) (hz : col 16 ≠ col z) :
    ∀ u v, joined E z u v → col u ≠ col v := by
  intro u v huv
  rcases huv with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have p := h _ he
    by_cases le : u ≤ v
    · simpa [min_eq_left le, max_eq_right le] using p
    · have ge := Nat.le_of_lt (Nat.lt_of_not_ge le)
      simpa [min_eq_right ge, max_eq_left ge] using p.symm
  · exact hz
  · exact hz.symm

end PEqualNP.Outside.L_lib_27484

open PEqualNP.Outside.L_lib_27484

theorem PEqualNP.Outside.L_lib_27484 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 23), (0, 33), (0, 34), (1, 2), (1, 8), (1, 33), (1, 38), (2, 3), (2, 25), (3, 4), (3, 6), (3, 8), (3, 19), (3, 26), (3, 28), (3, 34), (3, 39), (4, 13), (4, 24), (5, 7), (5, 18), (5, 22), (5, 25), (6, 14), (6, 15), (7, 13), (7, 24), (7, 38), (9, 15), (9, 24), (9, 33), (9, 38), (10, 20), (10, 21), (10, 27), (10, 30), (11, 14), (11, 15), (11, 23), (11, 33), (12, 29), (12, 32), (12, 35), (12, 36), (13, 18), (13, 26), (14, 17), (14, 28), (15, 19), (16, 22), (16, 25), (16, 29), (16, 36), (17, 18), (17, 22), (17, 23), (18, 31), (19, 24), (20, 32), (20, 36), (20, 37), (21, 29), (21, 39), (22, 28), (23, 31), (25, 38), (26, 31), (27, 29), (27, 35), (27, 37), (30, 36), (30, 39), (31, 34), (32, 35), (32, 37), (35, 37)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E edges ⟨col, h⟩
  by_cases hz : col 16 = col 3
  · have h39 : col 3 ≠ col 39 := h (3,39) (by subst E; decide +kernel)
    apply tower (finRotate 3) (m := 3) (by exact ⟨1, rfl⟩) three 39 (joined E 39)
      _ _ _ col (properJoined h (hz ▸ h39))
    all_goals subst E; decide +kernel
  · apply tower (finRotate 9) (m := 2) (by exact ⟨4, rfl⟩) nine 3 (joined E 3)
      _ _ _ col (properJoined h hz)
    all_goals subst E; decide +kernel
