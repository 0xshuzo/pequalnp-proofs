import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_231_aux.Secant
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

abbrev Row := Fin 4 → ℂ
abbrev E := Fin 4 × Fin 4 → ℂ
def e1 (u : Row) : ℂ := u 0 + u 1 + u 2 + u 3
def e2 (u : Row) : ℂ := u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3
def e3 (u : Row) : ℂ := u 0 * u 1 * u 2 + u 0 * u 1 * u 3 + u 0 * u 2 * u 3 + u 1 * u 2 * u 3
def e4 (u : Row) : ℂ := u 0 * u 1 * u 2 * u 3

def sheet (u : Row) (s t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => s+t*u i*u j
set_option maxHeartbeats 2400000 in
theorem bernstein (u : Row) (s t : ℂ) :
    (sheet u s t).permanent = 24*s^4 + 6*s^3*t*(e1 u)^2 + 4*s^2*t^2*(e2 u)^2 +
      6*s*t^3*(e3 u)^2 + 24*t^4*(e4 u)^2 := by
  rw [permanent_four]
  simp only [sheet,Matrix.of_apply,e1,e2,e3,e4]
  ring
theorem root (u : Row) (i : Fin 4) :
    (u i)^4-e1 u*(u i)^3+e2 u*(u i)^2-e3 u*u i+e4 u=0 := by
  fin_cases i <;> simp [e1,e2,e3,e4] <;> ring
theorem endpointSquares (u : Row) (h : ∀ t : ℂ, (sheet u (1-t) t).permanent=24) :
    (e1 u)^2=16 ∧ (e2 u)^2=36 ∧ (e3 u)^2=16 ∧ (e4 u)^2=1 := by
  have h0 := h (1)
  rw [bernstein] at h0
  have h1 := h (-1)
  rw [bernstein] at h1
  have h2 := h (2)
  rw [bernstein] at h2
  have h3 := h (-2)
  rw [bernstein] at h3
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (1/9) * h0 + (-1/9) * h1 + (-1/72) * h2 + (1/72) * h3
  · linear_combination (2/3) * h0 + (-1/3) * h1 + (-7/96) * h2 + (5/96) * h3
  · linear_combination (19/36) * h0 + (-1/12) * h1 + (-1/24) * h2 + (1/72) * h3
  · linear_combination (1/24) * h0
theorem directionSquares (u : Row) (h : ∀ t : ℂ, (sheet u 1 t).permanent=24) :
    (e1 u)^2=0 ∧ (e2 u)^2=0 ∧ (e3 u)^2=0 ∧ (e4 u)^2=0 := by
  have h0 := h (1)
  rw [bernstein] at h0
  have h1 := h (-1)
  rw [bernstein] at h1
  have h2 := h (2)
  rw [bernstein] at h2
  have h3 := h (-2)
  rw [bernstein] at h3
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (1/9) * h0 + (-1/9) * h1 + (-1/72) * h2 + (1/72) * h3
  · linear_combination (1/6) * h0 + (1/6) * h1 + (-1/96) * h2 + (-1/96) * h3
  · linear_combination (-1/36) * h0 + (1/36) * h1 + (1/72) * h2 + (-1/72) * h3
  · linear_combination (-1/144) * h0 + (-1/144) * h1 + (1/576) * h2 + (1/576) * h3

def Level (L : Submodule ℂ E) : Prop := ∀ A ∈ L,
  Matrix.permanent (Matrix.of fun i j : Fin 4 => 1+A (i,j))=24
theorem endpoint (L : Submodule ℂ E) (h : Level L) (u : Row)
    (hit : (fun z : Fin 4 × Fin 4 => u z.1 * u z.2 - 1) ∈ L) :
    (e1 u)^2=16 ∧ (e2 u)^2=36 ∧ (e3 u)^2=16 ∧ (e4 u)^2=1 := by
  apply endpointSquares
  intro t
  have eqn := h _ (L.smul_mem t hit)
  convert eqn using 1
  congr 1
  ext i j
  simp [sheet]
  ring
theorem noRankOne (L : Submodule ℂ E) (h : Level L) (u : Row)
    (hit : (fun z : Fin 4 × Fin 4 => u z.1 * u z.2) ∈ L) : u=0 := by
  have hs : ∀ t : ℂ, (sheet u 1 t).permanent=24 := by
    intro t
    have eqn := h _ (L.smul_mem t hit)
    convert eqn using 1
    congr 1
    ext i j
    simp [sheet]
    ring
  obtain ⟨h1,h2,h3,h4⟩ := directionSquares u hs
  have v1 : e1 u=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp h1
  have v2 : e2 u=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp h2
  have v3 : e3 u=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp h3
  have v4 : e4 u=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp h4
  funext i
  have eqn := root u i
  simpa [v1,v2,v3,v4] using eqn
end PEqualNP.Outside.L_gct_231_aux.Secant
