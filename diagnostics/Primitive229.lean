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


def surface (w x y z a b c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
 Matrix.of ![![2,a + c*x + 1,a*w + c*w^2*x + 1,a*w^2 + c*w*x + 1],
    ![-a + c*x + 1,c*y + 2,b*w^2 + c*z + 1,-b*w + c*w*z + 1],
    ![-a*w + c*w^2*x + 1,-b*w^2 + c*z + 1,c*w^2*y + 2,b + c*w^2*z + 1],
    ![-a*w^2 + c*w*x + 1,b*w + c*w*z + 1,-b + c*w^2*z + 1,c*w*y + 2]]
def cubic (w x y z : ℂ) : ℂ := -12*w*x^2*z + 6*w*x*y*z + 6*w*y*z^2 - 12*x^2*z + 6*x*y^2 + 6*x*y*z + 2*y^3 + 4*z^3
def quad (w y z : ℂ) : ℂ := 3*w*z^2 + y^2 - y*z*(2*w + 2)
set_option maxHeartbeats 4000000 in
theorem law (w x y z a b c : ℂ) (hw : w^2+w+1=0) :
 (surface w x y z a b c).permanent = 65+c^3*cubic w x y z +
 c^2*(3*b^2*x^2-6*a*b*x*(2*w*y-w*z+y+z)-3*a^2*quad w y z) := by
 simp [surface,permanent_four,cubic,quad]
 linear_combination (a^2*b^2*w^6 + a^2*b^2 + 3*a^2*c^2*y^2 - 6*a^2*c^2*y*z - 5*a^2 + 6*a*b*c^2*x*y + 6*a*b*c^2*x*z + 2*a*b*c*z - 4*b^2*c^2*x^2 - 2*b^2*c*x - 2*b^2*c*y - 5*b^2 + 12*c^3*x^2*z - 6*c^3*x*y^2 - 6*c^3*x*y*z - 2*c^3*y^3 - 4*c^3*z^3 + 5*c^2*x^2 + 6*c^2*x*z + 5*c^2*z^2 + 22*c*x + 16*c*y + 22*c*z + w^5*(-a^2*b^2 + 2*a*b*c^2*x*z) + w^4*(-2*a^2*b^2 - a^2*c^2*y^2 - 2*a^2*c*y - 4*a*b*c^2*x*z + 2*a*b*c*x - 2*a*b*c*z + c^4*x^2*z^2) + w^3*(3*a^2*b^2 + a^2*c^2*y^2 - 4*a^2*c^2*y*z + 2*a^2*c*y - 4*a^2*c*z + 4*a*b*c^2*x*y + 2*a*b*c^2*x*z + 2*a*b*c*y + 4*a*b*c*z - 2*b^2*c*y + 4*b^2*c*z + c^4*x^2*y^2 + 2*c^4*x^2*y*z + c^4*x^2*z^2 + 2*c^3*x^2*y + 6*c^3*x^2*z + 2*c^3*x*z^2) + w^2*(-2*a^2*b^2 + 4*a^2*c^2*y*z - 9*a^2*c^2*z^2 - 4*a^2*c*y - 2*a^2*c*z - 5*a^2 - 10*a*b*c^2*x*y + 4*a*b*c^2*x*z - 6*a*b*c*x - 4*a*b*c*y - 4*b^2*c*z - 5*b^2 + c^4*x^2*z^2 + 2*c^3*x^2*y - 2*c^3*x^2*z + 4*c^3*x*y*z + 2*c^3*x*z^2 + 4*c^3*y*z^2 + 5*c^2*x^2 + 6*c^2*x*z + 5*c^2*z^2) + w*(-a^2*b^2 - 3*a^2*c^2*y^2 + 9*a^2*c^2*z^2 - 2*a^2*c*y - 4*a^2*c*z - a^2 + 6*a*b*c^2*x*y - 10*a*b*c^2*x*z + 4*a*b*c*x + 2*a*b*c*y - 4*a*b*c*z + 4*b^2*c^2*x^2 + 4*b^2*c*x + 2*b^2*c*y + 4*b^2*c*z + 11*b^2 + 2*c^3*x^2*y + 2*c^3*x^2*z + 6*c^3*x*y^2 + 2*c^3*x*y*z + 2*c^3*x*z^2 + 2*c^3*y^3 - 4*c^3*y*z^2 + 4*c^3*z^3 + c^2*x^2 + 12*c^2*x*y + 8*c^2*x*z + 5*c^2*y^2 + 6*c^2*y*z + c^2*z^2))*hw

theorem noOpposite (w x y z : ℂ) (hw : w^2+w+1=0)
 (level : ∀ a b c, (surface w x y z a b c).permanent=65) : x=0 ∧ y=0 ∧ z=0 := by
 have h0 := level 0 0 1
 have h1 := level 0 1 1
 have h2 := level 1 0 1
 rw [law _ _ _ _ _ _ _ hw] at h0 h1 h2
 have hx : x^2=0 := by linear_combination (h1-h0)/3
 have X := (pow_eq_zero_iff (n:=2) (by decide)).mp hx
 subst x
 have Hq : y^2-2*(w+1)*y*z+3*w*z^2=0 := by unfold quad at h2; linear_combination (h0-h2)/3
 have Hc : y^3+3*w*y*z^2+2*z^3=0 := by unfold cubic at h0; linear_combination h0/2
 have Hk : z^2*(w*y+2*z)=0 := by
  linear_combination (Hc-(2*w*z + y + 2*z)*Hq)/4+(-y*z^2 + 3*z^3/2)*hw

 rcases mul_eq_zero.mp Hk with hz|hz
 · have Z := (pow_eq_zero_iff (n:=2) (by decide)).mp hz
   subst z
   simp at Hq
   exact ⟨rfl,Hq,rfl⟩
 · have Z : z = -(w*y)/2 := by linear_combination hz/2
   subst z
   have HY : 3*y^2=0 := by
    linear_combination 4*Hq+(-3*w*y^2 - y^2)*hw
   have Y : y=0 := (pow_eq_zero_iff (n:=2) (by decide)).mp ((mul_eq_zero.mp HY).resolve_left (by norm_num))
   simp [Y]

def pencil (w a b : ℂ) : Fin 4 → Fin 4 → ℂ := ![![0,a,a*w,a*w^2],
    ![-a,0,b*w^2,-b*w],
    ![-a*w,-b*w^2,0,b],
    ![-a*w^2,b*w,-b,0]]
def param (w : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 × Fin 4 → ℂ) where
 toFun v p := pencil w (v 0) (v 1) p.1 p.2
 map_add' u v := by funext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> simp [pencil] <;> ring
 map_smul' k v := by funext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> simp [pencil] <;> ring

theorem skewTwo : ∃ L : Submodule ℂ (Fin 4 × Fin 4 → ℂ), Module.finrank ℂ L=2 ∧
 (∀ t∈L, ∀ i j, t (i,j) = -t (j,i)) ∧
 ∀ t∈L, Matrix.permanent (Matrix.of fun (i j : Fin 4) => (if i=j then (2:ℂ) else 1)+t (i,j))=65 := by
 obtain ⟨w,hw⟩ := exists_root
 have inj : Function.Injective (param w) := by
  intro v u h
  have h1 : v 0=u 0 := congrFun h (0,1)
  have h2 : v 1=u 1 := congrFun h (2,3)
  funext i; fin_cases i <;> assumption
 refine ⟨LinearMap.range (param w),by rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun],?_,?_⟩
 · rintro t ⟨v,rfl⟩ i j
   fin_cases i <;> fin_cases j <;> simp [param,pencil] <;> ring
 · rintro t ⟨v,rfl⟩
   have eq : (Matrix.of fun (i j : Fin 4) => (if i=j then (2:ℂ) else 1)+param w v (i,j)) =
       surface w 0 0 0 (v 0) (v 1) 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [param,pencil,surface] <;> ring
   rw [eq,law _ _ _ _ _ _ _ hw]
   ring
end
end PEqualNP.Outside.Transpose229
