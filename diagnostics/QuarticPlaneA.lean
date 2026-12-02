import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_231_aux.QuarticPlane
open Finset
variable {R : Type*} [CommRing R] {n k : ℕ}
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

def A (x : ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![x^3 + 2*x^2 - 1, -1, x^3 + x^2 - 3*x - 3, -x^2 - x + 1],
   ![-1, -x^3 + 2*x^2 - 1, -x^2 + x + 1, -x^3 + x^2 + 3*x - 3],
   ![x^3 + x^2 - 3*x - 3, -x^2 + x + 1, -3*x^3 - 2*x^2 + 10*x + 7, -1],
   ![-x^2 - x + 1, -x^3 + x^2 + 3*x - 3, -1, 3*x^3 - 2*x^2 - 10*x + 7]]
def B (x : ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![x^3 - 4*x - 1, 2*x^2 - 1, -x^3 - x^2 + x + 1, -2*x^3 + x^2 + 7*x - 3],
   ![2*x^2 - 1, -x^3 + 4*x - 1, 2*x^3 + x^2 - 7*x - 3, x^3 - x^2 - x + 1],
   ![-x^3 - x^2 + x + 1, 2*x^3 + x^2 - 7*x - 3, x^3 - 2*x - 1, 7 - 2*x^2],
   ![-2*x^3 + x^2 + 7*x - 3, x^3 - x^2 - x + 1, 7 - 2*x^2, -x^3 + 2*x - 1]]
def u (x : ℂ) : Fin 4 → ℂ := ![x^3 + x^2 - 2*x - 1, -x^3 + x^2 + 2*x - 1, -x^3 - x^2 + 4*x + 3, x^3 - x^2 - 4*x + 3]
def pencil (x s t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => 1 + s * A x i j + t * B x i j

theorem parameter : ∃ x : ℂ, x^4-4*x^2+2=0 := by
  let a : ℝ := Real.sqrt 2
  let b : ℝ := Real.sqrt (2 + a)
  have ha : a^2=2 := Real.sq_sqrt (by norm_num)
  have hna : 0 ≤ a := Real.sqrt_nonneg _
  have hb : b^2=2+a := Real.sq_sqrt (by linarith)
  have eqn : b^4-4*b^2+2=0 := by
    rw [show b^4=(b^2)^2 by ring, hb]
    nlinarith
  exact ⟨(b : ℂ), by exact_mod_cast eqn⟩

theorem independent (x : ℂ) (hx : x^4-4*x^2+2=0) (s t : ℂ)
    (zero : ∀ i j, s*A x i j + t*B x i j=0) : s=0 ∧ t=0 := by
  have h1 := zero 0 1
  have h2 := zero 2 3
  change s*(-1)+t*(2*x^2-1)=0 at h1
  change s*(-1)+t*(7 - 2*x^2)=0 at h2
  have neq : 4*x^2-8 ≠ 0 := by
    intro z
    have e : x^2=2 := by linear_combination z/4
    rw [show x^4=(x^2)^2 by ring, e] at hx
    norm_num at hx
  have e : (4*x^2-8)*t=0 := by linear_combination h1-h2
  have ht : t=0 := (mul_eq_zero.mp e).resolve_left neq
  simp [ht] at h1
  exact ⟨h1,ht⟩

theorem symmetric (x : ℂ) (i j : Fin 4) : A x i j=A x j i ∧ B x i j=B x j i := by
  fin_cases i <;> fin_cases j <;> exact ⟨rfl,rfl⟩

theorem rankOne (x : ℂ) (hx : x^4-4*x^2+2=0) (i j : Fin 4) :
    1 + 2*A x i j = u x i*u x j := by
  fin_cases i <;> fin_cases j
  · change 1+2*(x^3 + 2*x^2 - 1)=(x^3 + x^2 - 2*x - 1)*(x^3 + x^2 - 2*x - 1)
    linear_combination (-x^2 - 2*x - 1) * hx
  · change 1+2*(-1)=(x^3 + x^2 - 2*x - 1)*(-x^3 + x^2 + 2*x - 1)
    linear_combination (x^2 - 1) * hx
  · change 1+2*(x^3 + x^2 - 3*x - 3)=(x^3 + x^2 - 2*x - 1)*(-x^3 - x^2 + 4*x + 3)
    linear_combination (x^2 + 2*x - 1) * hx
  · change 1+2*(-x^2 - x + 1)=(x^3 + x^2 - 2*x - 1)*(x^3 - x^2 - 4*x + 3)
    linear_combination (3 - x^2) * hx
  · change 1+2*(-1)=(-x^3 + x^2 + 2*x - 1)*(x^3 + x^2 - 2*x - 1)
    linear_combination (x^2 - 1) * hx
  · change 1+2*(-x^3 + 2*x^2 - 1)=(-x^3 + x^2 + 2*x - 1)*(-x^3 + x^2 + 2*x - 1)
    linear_combination (-x^2 + 2*x - 1) * hx
  · change 1+2*(-x^2 + x + 1)=(-x^3 + x^2 + 2*x - 1)*(-x^3 - x^2 + 4*x + 3)
    linear_combination (3 - x^2) * hx
  · change 1+2*(-x^3 + x^2 + 3*x - 3)=(-x^3 + x^2 + 2*x - 1)*(x^3 - x^2 - 4*x + 3)
    linear_combination (x^2 - 2*x - 1) * hx
  · change 1+2*(x^3 + x^2 - 3*x - 3)=(-x^3 - x^2 + 4*x + 3)*(x^3 + x^2 - 2*x - 1)
    linear_combination (x^2 + 2*x - 1) * hx
  · change 1+2*(-x^2 + x + 1)=(-x^3 - x^2 + 4*x + 3)*(-x^3 + x^2 + 2*x - 1)
    linear_combination (3 - x^2) * hx
  · change 1+2*(-3*x^3 - 2*x^2 + 10*x + 7)=(-x^3 - x^2 + 4*x + 3)*(-x^3 - x^2 + 4*x + 3)
    linear_combination (-x^2 - 2*x + 3) * hx
  · change 1+2*(-1)=(-x^3 - x^2 + 4*x + 3)*(x^3 - x^2 - 4*x + 3)
    linear_combination (x^2 - 5) * hx
  · change 1+2*(-x^2 - x + 1)=(x^3 - x^2 - 4*x + 3)*(x^3 + x^2 - 2*x - 1)
    linear_combination (3 - x^2) * hx
  · change 1+2*(-x^3 + x^2 + 3*x - 3)=(x^3 - x^2 - 4*x + 3)*(-x^3 + x^2 + 2*x - 1)
    linear_combination (x^2 - 2*x - 1) * hx
  · change 1+2*(-1)=(x^3 - x^2 - 4*x + 3)*(-x^3 - x^2 + 4*x + 3)
    linear_combination (x^2 - 5) * hx
  · change 1+2*(3*x^3 - 2*x^2 - 10*x + 7)=(x^3 - x^2 - 4*x + 3)*(x^3 - x^2 - 4*x + 3)
    linear_combination (-x^2 + 2*x + 3) * hx
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
theorem constant (x s t : ℂ) (hx : x^4-4*x^2+2=0) : (pencil x s t).permanent=24 := by
  rw [permanent_four]
  simp only [pencil, Matrix.of_apply]
  change (1+s*(x^3 + 2*x^2 - 1)+t*(x^3 - 4*x - 1))*(1+s*(-x^3 + 2*x^2 - 1)+t*(-x^3 + 4*x - 1))*(1+s*(-3*x^3 - 2*x^2 + 10*x + 7)+t*(x^3 - 2*x - 1))*(1+s*(3*x^3 - 2*x^2 - 10*x + 7)+t*(-x^3 + 2*x - 1))+
    (1+s*(x^3 + 2*x^2 - 1)+t*(x^3 - 4*x - 1))*(1+s*(-x^3 + 2*x^2 - 1)+t*(-x^3 + 4*x - 1))*(1+s*(-1)+t*(7 - 2*x^2))*(1+s*(-1)+t*(7 - 2*x^2))+
    (1+s*(x^3 + 2*x^2 - 1)+t*(x^3 - 4*x - 1))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(3*x^3 - 2*x^2 - 10*x + 7)+t*(-x^3 + 2*x - 1))+
    (1+s*(x^3 + 2*x^2 - 1)+t*(x^3 - 4*x - 1))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(-1)+t*(7 - 2*x^2))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))+
    (1+s*(x^3 + 2*x^2 - 1)+t*(x^3 - 4*x - 1))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(-1)+t*(7 - 2*x^2))+
    (1+s*(x^3 + 2*x^2 - 1)+t*(x^3 - 4*x - 1))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))*(1+s*(-3*x^3 - 2*x^2 + 10*x + 7)+t*(x^3 - 2*x - 1))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))+
    (1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-3*x^3 - 2*x^2 + 10*x + 7)+t*(x^3 - 2*x - 1))*(1+s*(3*x^3 - 2*x^2 - 10*x + 7)+t*(-x^3 + 2*x - 1))+
    (1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-1)+t*(7 - 2*x^2))*(1+s*(-1)+t*(7 - 2*x^2))+
    (1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(3*x^3 - 2*x^2 - 10*x + 7)+t*(-x^3 + 2*x - 1))+
    (1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(-1)+t*(7 - 2*x^2))*(1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))+
    (1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))*(1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(-1)+t*(7 - 2*x^2))+
    (1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))*(1+s*(-3*x^3 - 2*x^2 + 10*x + 7)+t*(x^3 - 2*x - 1))*(1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))+
    (1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(3*x^3 - 2*x^2 - 10*x + 7)+t*(-x^3 + 2*x - 1))+
    (1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-1)+t*(7 - 2*x^2))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))+
    (1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(-x^3 + 2*x^2 - 1)+t*(-x^3 + 4*x - 1))*(1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(3*x^3 - 2*x^2 - 10*x + 7)+t*(-x^3 + 2*x - 1))+
    (1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(-x^3 + 2*x^2 - 1)+t*(-x^3 + 4*x - 1))*(1+s*(-1)+t*(7 - 2*x^2))*(1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))+
    (1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))*(1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))+
    (1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))+
    (1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))*(1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(-1)+t*(7 - 2*x^2))+
    (1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))*(1+s*(-1)+t*(2*x^2 - 1))*(1+s*(-3*x^3 - 2*x^2 + 10*x + 7)+t*(x^3 - 2*x - 1))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))+
    (1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))*(1+s*(-x^3 + 2*x^2 - 1)+t*(-x^3 + 4*x - 1))*(1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(-1)+t*(7 - 2*x^2))+
    (1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))*(1+s*(-x^3 + 2*x^2 - 1)+t*(-x^3 + 4*x - 1))*(1+s*(-3*x^3 - 2*x^2 + 10*x + 7)+t*(x^3 - 2*x - 1))*(1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))+
    (1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(x^3 + x^2 - 3*x - 3)+t*(-x^3 - x^2 + x + 1))*(1+s*(-x^3 + x^2 + 3*x - 3)+t*(x^3 - x^2 - x + 1))+
    (1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(-x^2 + x + 1)+t*(2*x^3 + x^2 - 7*x - 3))*(1+s*(-x^2 - x + 1)+t*(-2*x^3 + x^2 + 7*x - 3))=24
  linear_combination (4*s^4*x^8 - 20*s^4*x^6 + 32*s^4*x^4 - 48*s^4*x^2 + 76*s^4 + 16*s^3*t*x^8 - 128*s^3*t*x^6 + 288*s^3*t*x^4 - 128*s^3*t*x^2 - 144*s^3*t - 24*s^3*x^4 + 80*s^3*x^2 - 64*s^3 + 40*s^2*t^2*x^8 - 296*s^2*t^2*x^6 + 576*s^2*t^2*x^4 - 96*s^2*t^2*x^2 + 72*s^2*t^2 + 8*s^2*t*x^4 - 16*s^2*t*x^2 + 192*s^2*t - 8*s^2*x^2 + 8*s^2 - 16*s*t^3*x^8 - 32*s*t^3*x^6 + 544*s*t^3*x^4 - 768*s*t^3*x^2 - 144*s*t^3 + 88*s*t^2*x^4 - 400*s*t^2*x^2 + 192*s*t^2 + 48*s*t*x^2 - 176*s*t + 20*t^4*x^8 - 100*t^4*x^6 + 224*t^4*x^4 - 240*t^4*x^2 + 76*t^4 - 72*t^3*x^4 + 208*t^3*x^2 - 64*t^3 - 8*t^2*x^2 + 8*t^2) * hx
end PEqualNP.Outside.L_gct_231_aux.QuarticPlane
