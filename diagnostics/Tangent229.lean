import PEqualNP.Defs

namespace PEqualNP.Outside.Transpose229
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {n k : ℕ}

/-- The permutation of `Fin (n + 1)` that sends `Fin.last n` to `i` and `Fin.castSucc j` to
`i.succAbove (τ j)`. -/
def insertLast (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr τ).trans (finSuccEquiv' i).symm)

@[simp]
theorem insertLast_last (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insertLast i τ (Fin.last n) = i := by
  simp [insertLast]

@[simp]
theorem insertLast_castSucc (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    insertLast i τ (Fin.castSucc j) = i.succAbove (τ j) := by
  simp [insertLast]

/-- Every permutation of `Fin (n + 1)` is `insertLast i τ` for exactly one pair `(i, τ)`. -/
theorem insertLast_bijective :
    Function.Bijective fun x : Fin (n + 1) × Equiv.Perm (Fin n) => insertLast x.1 x.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, τ⟩ ⟨i', τ'⟩ h
    have h' : insertLast i τ = insertLast i' τ' := h
    have hi : i = i' := by
      have := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) h'
      simpa using this
    subst hi
    have hτ : τ = τ' := by
      refine Equiv.ext fun j => ?_
      have := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.castSucc j)) h'
      simpa using this
    rw [hτ]
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- Expansion of the permanent along the last column. -/
theorem permanent_succ_last (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M.permanent =
      ∑ i, M i (Fin.last n) * (M.submatrix i.succAbove Fin.castSucc).permanent := by
  unfold Matrix.permanent
  refine (insertLast_bijective.sum_comp
    (fun σ : Equiv.Perm (Fin (n + 1)) => ∏ i, M (σ i) i)).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [Fin.prod_univ_castSucc, mul_comm]
  simp

theorem permanent_three (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A.permanent = A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 + A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 + A 0 2 * A 1 1 * A 2 0 := by
  have hu : (univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  unfold Matrix.permanent
  rw [hu, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [Fin.prod_univ_three, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.Perm.one_apply]
  simp
  ring

theorem permanent_four (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.permanent =
      A 0 0 * A 1 1 * A 2 2 * A 3 3 +
      A 0 0 * A 1 1 * A 2 3 * A 3 2 +
      A 0 0 * A 1 2 * A 2 1 * A 3 3 +
      A 0 0 * A 1 2 * A 2 3 * A 3 1 +
      A 0 0 * A 1 3 * A 2 1 * A 3 2 +
      A 0 0 * A 1 3 * A 2 2 * A 3 1 +
      A 0 1 * A 1 0 * A 2 2 * A 3 3 +
      A 0 1 * A 1 0 * A 2 3 * A 3 2 +
      A 0 1 * A 1 2 * A 2 0 * A 3 3 +
      A 0 1 * A 1 2 * A 2 3 * A 3 0 +
      A 0 1 * A 1 3 * A 2 0 * A 3 2 +
      A 0 1 * A 1 3 * A 2 2 * A 3 0 +
      A 0 2 * A 1 0 * A 2 1 * A 3 3 +
      A 0 2 * A 1 0 * A 2 3 * A 3 1 +
      A 0 2 * A 1 1 * A 2 0 * A 3 3 +
      A 0 2 * A 1 1 * A 2 3 * A 3 0 +
      A 0 2 * A 1 3 * A 2 0 * A 3 1 +
      A 0 2 * A 1 3 * A 2 1 * A 3 0 +
      A 0 3 * A 1 0 * A 2 1 * A 3 2 +
      A 0 3 * A 1 0 * A 2 2 * A 3 1 +
      A 0 3 * A 1 1 * A 2 0 * A 3 2 +
      A 0 3 * A 1 1 * A 2 2 * A 3 0 +
      A 0 3 * A 1 2 * A 2 0 * A 3 1 +
      A 0 3 * A 1 2 * A 2 1 * A 3 0 := by
  have h00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := by decide
  have h01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
  have h02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have h11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
  have h12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have h21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have h22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have h31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have h32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  have c0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := by decide
  have c1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := by decide
  have c2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := by decide
  have hl : Fin.last 3 = (3 : Fin 4) := by decide
  rw [permanent_succ_last, Fin.sum_univ_four]
  simp only [permanent_three, Matrix.submatrix_apply,
    h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, c0, c1, c2, hl]
  ring

theorem exists_root : ∃ w : ℂ, w ^ 2 + w + 1 = 0 := by
  have hs : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨(-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2, by linear_combination hs / 4⟩



private def delta (M Z : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
(M 0 0)*(M 1 1)*(M 2 2)*(Z 3 3) + (M 0 0)*(M 1 1)*(M 2 3)*(Z 3 2) + (M 0 0)*(M 1 1)*(M 3 2)*(Z 2 3) + (M 0 0)*(M 1 1)*(M 3 3)*(Z 2 2) + (M 0 0)*(M 1 2)*(M 2 1)*(Z 3 3) + (M 0 0)*(M 1 2)*(M 2 3)*(Z 3 1) + (M 0 0)*(M 1 2)*(M 3 1)*(Z 2 3) + (M 0 0)*(M 1 2)*(M 3 3)*(Z 2 1) + (M 0 0)*(M 1 3)*(M 2 1)*(Z 3 2) + (M 0 0)*(M 1 3)*(M 2 2)*(Z 3 1) + (M 0 0)*(M 1 3)*(M 3 1)*(Z 2 2) + (M 0 0)*(M 1 3)*(M 3 2)*(Z 2 1) + (M 0 0)*(M 2 1)*(M 3 2)*(Z 1 3) + (M 0 0)*(M 2 1)*(M 3 3)*(Z 1 2) + (M 0 0)*(M 2 2)*(M 3 1)*(Z 1 3) + (M 0 0)*(M 2 2)*(M 3 3)*(Z 1 1) + (M 0 0)*(M 2 3)*(M 3 1)*(Z 1 2) + (M 0 0)*(M 2 3)*(M 3 2)*(Z 1 1) + (M 0 1)*(M 1 0)*(M 2 2)*(Z 3 3) + (M 0 1)*(M 1 0)*(M 2 3)*(Z 3 2) + (M 0 1)*(M 1 0)*(M 3 2)*(Z 2 3) + (M 0 1)*(M 1 0)*(M 3 3)*(Z 2 2) + (M 0 1)*(M 1 2)*(M 2 0)*(Z 3 3) + (M 0 1)*(M 1 2)*(M 2 3)*(Z 3 0) + (M 0 1)*(M 1 2)*(M 3 0)*(Z 2 3) + (M 0 1)*(M 1 2)*(M 3 3)*(Z 2 0) + (M 0 1)*(M 1 3)*(M 2 0)*(Z 3 2) + (M 0 1)*(M 1 3)*(M 2 2)*(Z 3 0) + (M 0 1)*(M 1 3)*(M 3 0)*(Z 2 2) + (M 0 1)*(M 1 3)*(M 3 2)*(Z 2 0) + (M 0 1)*(M 2 0)*(M 3 2)*(Z 1 3) + (M 0 1)*(M 2 0)*(M 3 3)*(Z 1 2) + (M 0 1)*(M 2 2)*(M 3 0)*(Z 1 3) + (M 0 1)*(M 2 2)*(M 3 3)*(Z 1 0) + (M 0 1)*(M 2 3)*(M 3 0)*(Z 1 2) + (M 0 1)*(M 2 3)*(M 3 2)*(Z 1 0) + (M 0 2)*(M 1 0)*(M 2 1)*(Z 3 3) + (M 0 2)*(M 1 0)*(M 2 3)*(Z 3 1) + (M 0 2)*(M 1 0)*(M 3 1)*(Z 2 3) + (M 0 2)*(M 1 0)*(M 3 3)*(Z 2 1) + (M 0 2)*(M 1 1)*(M 2 0)*(Z 3 3) + (M 0 2)*(M 1 1)*(M 2 3)*(Z 3 0) + (M 0 2)*(M 1 1)*(M 3 0)*(Z 2 3) + (M 0 2)*(M 1 1)*(M 3 3)*(Z 2 0) + (M 0 2)*(M 1 3)*(M 2 0)*(Z 3 1) + (M 0 2)*(M 1 3)*(M 2 1)*(Z 3 0) + (M 0 2)*(M 1 3)*(M 3 0)*(Z 2 1) + (M 0 2)*(M 1 3)*(M 3 1)*(Z 2 0) + (M 0 2)*(M 2 0)*(M 3 1)*(Z 1 3) + (M 0 2)*(M 2 0)*(M 3 3)*(Z 1 1) + (M 0 2)*(M 2 1)*(M 3 0)*(Z 1 3) + (M 0 2)*(M 2 1)*(M 3 3)*(Z 1 0) + (M 0 2)*(M 2 3)*(M 3 0)*(Z 1 1) + (M 0 2)*(M 2 3)*(M 3 1)*(Z 1 0) + (M 0 3)*(M 1 0)*(M 2 1)*(Z 3 2) + (M 0 3)*(M 1 0)*(M 2 2)*(Z 3 1) + (M 0 3)*(M 1 0)*(M 3 1)*(Z 2 2) + (M 0 3)*(M 1 0)*(M 3 2)*(Z 2 1) + (M 0 3)*(M 1 1)*(M 2 0)*(Z 3 2) + (M 0 3)*(M 1 1)*(M 2 2)*(Z 3 0) + (M 0 3)*(M 1 1)*(M 3 0)*(Z 2 2) + (M 0 3)*(M 1 1)*(M 3 2)*(Z 2 0) + (M 0 3)*(M 1 2)*(M 2 0)*(Z 3 1) + (M 0 3)*(M 1 2)*(M 2 1)*(Z 3 0) + (M 0 3)*(M 1 2)*(M 3 0)*(Z 2 1) + (M 0 3)*(M 1 2)*(M 3 1)*(Z 2 0) + (M 0 3)*(M 2 0)*(M 3 1)*(Z 1 2) + (M 0 3)*(M 2 0)*(M 3 2)*(Z 1 1) + (M 0 3)*(M 2 1)*(M 3 0)*(Z 1 2) + (M 0 3)*(M 2 1)*(M 3 2)*(Z 1 0) + (M 0 3)*(M 2 2)*(M 3 0)*(Z 1 1) + (M 0 3)*(M 2 2)*(M 3 1)*(Z 1 0) + (M 1 0)*(M 2 1)*(M 3 2)*(Z 0 3) + (M 1 0)*(M 2 1)*(M 3 3)*(Z 0 2) + (M 1 0)*(M 2 2)*(M 3 1)*(Z 0 3) + (M 1 0)*(M 2 2)*(M 3 3)*(Z 0 1) + (M 1 0)*(M 2 3)*(M 3 1)*(Z 0 2) + (M 1 0)*(M 2 3)*(M 3 2)*(Z 0 1) + (M 1 1)*(M 2 0)*(M 3 2)*(Z 0 3) + (M 1 1)*(M 2 0)*(M 3 3)*(Z 0 2) + (M 1 1)*(M 2 2)*(M 3 0)*(Z 0 3) + (M 1 1)*(M 2 2)*(M 3 3)*(Z 0 0) + (M 1 1)*(M 2 3)*(M 3 0)*(Z 0 2) + (M 1 1)*(M 2 3)*(M 3 2)*(Z 0 0) + (M 1 2)*(M 2 0)*(M 3 1)*(Z 0 3) + (M 1 2)*(M 2 0)*(M 3 3)*(Z 0 1) + (M 1 2)*(M 2 1)*(M 3 0)*(Z 0 3) + (M 1 2)*(M 2 1)*(M 3 3)*(Z 0 0) + (M 1 2)*(M 2 3)*(M 3 0)*(Z 0 1) + (M 1 2)*(M 2 3)*(M 3 1)*(Z 0 0) + (M 1 3)*(M 2 0)*(M 3 1)*(Z 0 2) + (M 1 3)*(M 2 0)*(M 3 2)*(Z 0 1) + (M 1 3)*(M 2 1)*(M 3 0)*(Z 0 2) + (M 1 3)*(M 2 1)*(M 3 2)*(Z 0 0) + (M 1 3)*(M 2 2)*(M 3 0)*(Z 0 1) + (M 1 3)*(M 2 2)*(M 3 1)*(Z 0 0)
set_option maxHeartbeats 4000000 in
private theorem firstZero (M Z : Matrix (Fin 4) (Fin 4) ℂ) (h : ∀ t : ℂ, (M+t • Z).permanent=65) : delta M Z=0 := by
 have h1 := h 1
 have h2 := h (-1)
 have h3 := h 2
 have h4 := h (-2)
 simp only [permanent_four,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h1 h2 h3 h4
 unfold delta
 linear_combination (8*(h1-h2)-(h3-h4))/12

def slice (w a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![![2,a + 1,a*w + 1,a*w^2 + 1],
![1 - a,2,b*w^2 + 1,-b*w + 1],
![-a*w + 1,-b*w^2 + 1,2,b + 1],
![-a*w^2 + 1,b*w + 1,1 - b,2]]

private def lin0 (w : ℂ) (Z : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := -4*(Z 0 1) + 4*(Z 1 0) - 4*w*((Z 0 2) - (Z 2 0)) + (6 - 6*w)*((Z 1 2) - (Z 2 1)) + ((Z 0 3) - (Z 3 0))*(4*w + 4) + ((Z 1 3) - (Z 3 1))*(6*w + 12) + ((Z 2 3) - (Z 3 2))*(12*w + 6)
set_option maxHeartbeats 4000000 in
private theorem lin0_zero (w : ℂ) (Z : Matrix (Fin 4) (Fin 4) ℂ) (hw : w^2+w+1=0)
 (h : ∀ a b, delta (slice w a b) Z=0) : lin0 w Z=0 := by
 have h0 := h (1) (0)
 have h1 := h (-1) (0)
 have h2 := h (2) (0)
 have h3 := h (-2) (0)
 simp [delta,slice] at h0 h1 h2 h3
 unfold lin0
 linear_combination (8*(h0-h1)-(h2-h3))/6+(6*(Z 0 1) + 6*(Z 0 2) + 10*(Z 0 3) - 6*(Z 1 0) + 6*(Z 1 3) - 6*(Z 2 0) + 6*(Z 2 3) - 10*(Z 3 0) - 6*(Z 3 1) - 6*(Z 3 2))*hw

private def lin1 (w : ℂ) (Z : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := -16*(Z 2 3) + 16*(Z 3 2) + 16*w*((Z 1 3) - (Z 3 1)) + ((Z 0 1) - (Z 1 0))*(-12*w - 6) + ((Z 0 2) - (Z 2 0))*(6*w + 12) + ((Z 0 3) - (Z 3 0))*(6*w - 6) + ((Z 1 2) - (Z 2 1))*(16*w + 16)
set_option maxHeartbeats 4000000 in
private theorem lin1_zero (w : ℂ) (Z : Matrix (Fin 4) (Fin 4) ℂ) (hw : w^2+w+1=0)
 (h : ∀ a b, delta (slice w a b) Z=0) : lin1 w Z=0 := by
 have h0 := h (0) (1)
 have h1 := h (0) (-1)
 have h2 := h (0) (2)
 have h3 := h (0) (-2)
 simp [delta,slice] at h0 h1 h2 h3
 unfold lin1
 linear_combination (8*(h0-h1)-(h2-h3))/6+(-6*(Z 0 1) + 6*(Z 0 2) + 6*(Z 1 0) + 10*(Z 1 2) + 6*(Z 1 3) - 6*(Z 2 0) - 10*(Z 2 1) - 6*(Z 2 3) - 6*(Z 3 1) + 6*(Z 3 2))*hw

private def lin2 (w : ℂ) (Z : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := 4*(Z 0 1) + 4*(Z 0 2) + 4*(Z 0 3) - 4*(Z 1 0) + 4*(Z 1 2) - 4*(Z 1 3) - 4*(Z 2 0) - 4*(Z 2 1) + 4*(Z 2 3) - 4*(Z 3 0) + 4*(Z 3 1) - 4*(Z 3 2)
set_option maxHeartbeats 4000000 in
private theorem lin2_zero (w : ℂ) (Z : Matrix (Fin 4) (Fin 4) ℂ) (hw : w^2+w+1=0)
 (h : ∀ a b, delta (slice w a b) Z=0) : lin2 w Z=0 := by
 have h0 := h (1) (1)
 have h1 := h (-1) (-1)
 have h2 := h (2) (2)
 have h3 := h (-2) (-2)
 simp [delta,slice] at h0 h1 h2 h3
 unfold lin2
 linear_combination ((h2-h3)-2*(h0-h1))/6+(2*(Z 0 1) + 4*(Z 0 2) + 4*(Z 0 3) - 2*(Z 1 0) + 4*(Z 1 2) - 4*(Z 1 3) - 4*(Z 2 0) - 4*(Z 2 1) + 2*(Z 2 3) - 4*(Z 3 0) + 4*(Z 3 1) - 2*(Z 3 2) + w^4*(-2*(Z 0 3) - 2*(Z 1 2) + 2*(Z 2 1) + 2*(Z 3 0)) + w^3*(2*(Z 0 2) + 2*(Z 0 3) + 2*(Z 1 2) - 2*(Z 1 3) - 2*(Z 2 0) - 2*(Z 2 1) - 2*(Z 3 0) + 2*(Z 3 1)) + w^2*(2*(Z 0 1) - 2*(Z 0 2) + 2*(Z 0 3) - 2*(Z 1 0) + 2*(Z 1 2) + 2*(Z 1 3) + 2*(Z 2 0) - 2*(Z 2 1) + 2*(Z 2 3) - 2*(Z 3 0) - 2*(Z 3 1) - 2*(Z 3 2)) + w*(-2*(Z 0 1) - 2*(Z 0 2) - 4*(Z 0 3) + 2*(Z 1 0) - 4*(Z 1 2) + 2*(Z 1 3) + 2*(Z 2 0) + 4*(Z 2 1) - 2*(Z 2 3) + 4*(Z 3 0) - 2*(Z 3 1) + 2*(Z 3 2)))*hw

private def lin3 (w : ℂ) (Z : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := 4*(Z 0 1) + 4*(Z 0 2) + 4*(Z 0 3) - 4*(Z 1 0) - 4*(Z 1 2) + 4*(Z 1 3) - 4*(Z 2 0) + 4*(Z 2 1) - 4*(Z 2 3) - 4*(Z 3 0) - 4*(Z 3 1) + 4*(Z 3 2)
set_option maxHeartbeats 4000000 in
private theorem lin3_zero (w : ℂ) (Z : Matrix (Fin 4) (Fin 4) ℂ) (hw : w^2+w+1=0)
 (h : ∀ a b, delta (slice w a b) Z=0) : lin3 w Z=0 := by
 have h0 := h (1) (-1)
 have h1 := h (-1) (1)
 have h2 := h (2) (-2)
 have h3 := h (-2) (2)
 simp [delta,slice] at h0 h1 h2 h3
 unfold lin3
 linear_combination ((h2-h3)-2*(h0-h1))/6+(2*(Z 0 1) + 4*(Z 0 2) + 4*(Z 0 3) - 2*(Z 1 0) - 4*(Z 1 2) + 4*(Z 1 3) - 4*(Z 2 0) + 4*(Z 2 1) - 2*(Z 2 3) - 4*(Z 3 0) - 4*(Z 3 1) + 2*(Z 3 2) + w^4*(-2*(Z 0 3) + 2*(Z 1 2) - 2*(Z 2 1) + 2*(Z 3 0)) + w^3*(2*(Z 0 2) + 2*(Z 0 3) - 2*(Z 1 2) + 2*(Z 1 3) - 2*(Z 2 0) + 2*(Z 2 1) - 2*(Z 3 0) - 2*(Z 3 1)) + w^2*(2*(Z 0 1) - 2*(Z 0 2) + 2*(Z 0 3) - 2*(Z 1 0) - 2*(Z 1 2) - 2*(Z 1 3) + 2*(Z 2 0) + 2*(Z 2 1) - 2*(Z 2 3) - 2*(Z 3 0) + 2*(Z 3 1) + 2*(Z 3 2)) + w*(-2*(Z 0 1) - 2*(Z 0 2) - 4*(Z 0 3) + 2*(Z 1 0) + 4*(Z 1 2) - 2*(Z 1 3) + 2*(Z 2 0) - 4*(Z 2 1) + 2*(Z 2 3) + 4*(Z 3 0) + 2*(Z 3 1) - 2*(Z 3 2)))*hw

theorem skewProjection (w : ℂ) (Z : Matrix (Fin 4) (Fin 4) ℂ) (hw : w^2+w+1=0)
 (level : ∀ a b t : ℂ, (slice w a b+t • Z).permanent=65) :
(Z 0 2) - (Z 2 0) - w*((Z 0 1) - (Z 1 0)) = 0 ∧
(Z 0 3) - (Z 3 0) - w^2*((Z 0 1) - (Z 1 0)) = 0 ∧
(Z 1 2) - (Z 2 1) - w^2*((Z 2 3) - (Z 3 2)) = 0 ∧
(Z 1 3) - (Z 3 1) + w*((Z 2 3) - (Z 3 2)) = 0 := by
 have h (a b : ℂ) := firstZero (slice w a b) Z (level a b)
 have h0 := lin0_zero w Z hw h
 unfold lin0 at h0
 have h1 := lin1_zero w Z hw h
 unfold lin1 at h1
 have h2 := lin2_zero w Z hw h
 unfold lin2 at h2
 have h3 := lin3_zero w Z hw h
 unfold lin3 at h3
 refine ⟨?_,?_,?_,?_⟩
 · linear_combination (-8*w/33 - 4/33)*h0+(3/22)*h1+(1/24 - w/24)*h2+(1/24 - w/24)*h3+(-32*(Z 0 2)/33 + 32*(Z 0 3)/33 - 16*(Z 1 2)/11 + 16*(Z 1 3)/11 + 32*(Z 2 0)/33 + 16*(Z 2 1)/11 + 32*(Z 2 3)/11 - 32*(Z 3 0)/33 - 16*(Z 3 1)/11 - 32*(Z 3 2)/11)*hw
 · linear_combination (8*w/33 + 4/33)*h0+(-3/22)*h1+(w/24 + 1/12)*h2+(w/24 + 1/12)*h3+(-(Z 0 1) + 32*(Z 0 2)/33 - 32*(Z 0 3)/33 + (Z 1 0) + 16*(Z 1 2)/11 - 16*(Z 1 3)/11 - 32*(Z 2 0)/33 - 16*(Z 2 1)/11 - 32*(Z 2 3)/11 + 32*(Z 3 0)/33 + 16*(Z 3 1)/11 + 32*(Z 3 2)/11)*hw
 · linear_combination (3/22)*h0+(2*w/33 + 1/33)*h1+(w/24 + 1/12)*h2+(-w/24 - 1/12)*h3+(8*(Z 0 1)/11 - 4*(Z 0 2)/11 - 4*(Z 0 3)/11 - 8*(Z 1 0)/11 - 32*(Z 1 2)/33 - 32*(Z 1 3)/33 + 4*(Z 2 0)/11 + 32*(Z 2 1)/33 - (Z 2 3) + 4*(Z 3 0)/11 + 32*(Z 3 1)/33 + (Z 3 2))*hw
 · linear_combination (3/22)*h0+(2*w/33 + 1/33)*h1+(w/24 - 1/24)*h2+(1/24 - w/24)*h3+(8*(Z 0 1)/11 - 4*(Z 0 2)/11 - 4*(Z 0 3)/11 - 8*(Z 1 0)/11 - 32*(Z 1 2)/33 - 32*(Z 1 3)/33 + 4*(Z 2 0)/11 + 32*(Z 2 1)/33 + 4*(Z 3 0)/11 + 32*(Z 3 1)/33)*hw
end
end PEqualNP.Outside.Transpose229
