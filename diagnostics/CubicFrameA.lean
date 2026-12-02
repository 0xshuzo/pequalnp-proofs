import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_230_aux
noncomputable section
open Finset
abbrev V := Fin 4 → ℂ
def P (a b c d : V) : ℂ :=
    a 0*b 1*c 2*d 3 +
    a 0*b 1*c 3*d 2 +
    a 0*b 2*c 1*d 3 +
    a 0*b 2*c 3*d 1 +
    a 0*b 3*c 1*d 2 +
    a 0*b 3*c 2*d 1 +
    a 1*b 0*c 2*d 3 +
    a 1*b 0*c 3*d 2 +
    a 1*b 2*c 0*d 3 +
    a 1*b 2*c 3*d 0 +
    a 1*b 3*c 0*d 2 +
    a 1*b 3*c 2*d 0 +
    a 2*b 0*c 1*d 3 +
    a 2*b 0*c 3*d 1 +
    a 2*b 1*c 0*d 3 +
    a 2*b 1*c 3*d 0 +
    a 2*b 3*c 0*d 1 +
    a 2*b 3*c 1*d 0 +
    a 3*b 0*c 1*d 2 +
    a 3*b 0*c 2*d 1 +
    a 3*b 1*c 0*d 2 +
    a 3*b 1*c 2*d 0 +
    a 3*b 2*c 0*d 1 +
    a 3*b 2*c 1*d 0

theorem eqPerm (a b c d : V) : Matrix.permanent (Matrix.of (![a,b,c,d])) = P a b c d := by
  simp [PEqualNP.Gct.Helpers.Sigma4Space.permanent_four,P]

theorem add0 (a b c d x : V) : P (a+x) b c d = P a b c d + P x b c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem smul0 (r : ℂ) (a b c d : V) : P (r • a) b c d = r * P a b c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem add1 (a b c d x : V) : P a (b+x) c d = P a b c d + P a x c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem smul1 (r : ℂ) (a b c d : V) : P a (r • b) c d = r * P a b c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem add2 (a b c d x : V) : P a b (c+x) d = P a b c d + P a b x d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem smul2 (r : ℂ) (a b c d : V) : P a b (r • c) d = r * P a b c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem add3 (a b c d x : V) : P a b c (d+x) = P a b c d + P a b c x := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem smul3 (r : ℂ) (a b c d : V) : P a b c (r • d) = r * P a b c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring

theorem symCD (a b c d : V) : P a b c d = P a b d c := by unfold P; ring
theorem symAB (a b c d : V) : P a b c d = P b a c d := by unfold P; ring
theorem swapAC (a b c d : V) : P a b c d = P c b a d := by unfold P; ring

-- The two row-pair parameters meet in the first row. The second difference
-- in x and first odd difference in y recover its x²y coefficient.
theorem repeated (a b c d u v s : V) (r t h : ℂ) (hr : r ≠ 0) (ht : t ≠ 0) (hh : h ≠ 0)
    (level : ∀ x y : ℂ, P (a + x • (r • v) + y • s) (b + x • (t • u))
      (c + y • (h • u)) d = 65) : P u u v d = 0 := by
  have z : r*t*h * P v u u d = 0 := by
    have e₁ := level 1 1
    have e₂ := level (-1) 1
    have e₃ := level 0 1
    have e₄ := level 1 (-1)
    have e₅ := level (-1) (-1)
    have e₆ := level 0 (-1)
    simp only [add0,add1,add2,smul0,smul1,smul2] at e₁ e₂ e₃ e₄ e₅ e₆
    linear_combination (e₁+e₂-2*e₃-e₄-e₅+2*e₆)/4
  rw [swapAC] at z
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (mul_ne_zero hr ht) hh)

def right (a b c : V) : V →ₗ[ℂ] ℂ where
  toFun := P a b c
  map_add' := fun x y => add3 a b c x y
  map_smul' := fun r x => smul3 r a b c x

def axis (i : Fin 4) : V := Pi.single i 1

theorem hollow (u : V) (i : Fin 4) : P u u (axis i) (axis i)=0 := by
  fin_cases i <;> norm_num [P,axis,Pi.single_apply]

theorem products (u : V) (z : ∀ i j,P u u (axis i) (axis j)=0) :
    ∀ i j : Fin 4,i≠j → u i*u j=0 := by
  have h01 := z 2 3
  norm_num [P,axis,Pi.single_apply] at h01
  have t01 : u 0*u 1=0 := by linear_combination h01/2
  have h02 := z 1 3
  norm_num [P,axis,Pi.single_apply] at h02
  have t02 : u 0*u 2=0 := by linear_combination h02/2
  have h03 := z 1 2
  norm_num [P,axis,Pi.single_apply] at h03
  have t03 : u 0*u 3=0 := by linear_combination h03/2
  have h12 := z 0 3
  norm_num [P,axis,Pi.single_apply] at h12
  have t12 : u 1*u 2=0 := by linear_combination h12/2
  have h13 := z 0 2
  norm_num [P,axis,Pi.single_apply] at h13
  have t13 : u 1*u 3=0 := by linear_combination h13/2
  have h23 := z 0 1
  norm_num [P,axis,Pi.single_apply] at h23
  have t23 : u 2*u 3=0 := by linear_combination h23/2

  intro i j ij
  fin_cases i <;> fin_cases j <;> first | contradiction | assumption | (rw [mul_comm];assumption)

theorem sparse (w : Fin 4 → V)
    (sp : ∀ z : V, ∃ a : Fin 4 → ℂ,z=∑ j, a j • w j)
    (cub : ∀ i j,i≠j → ∀ d, P (w i) (w i) (w j) d=0) :
    ∀ i k l,k≠l → w i k*w i l=0 := by
  classical
  intro i
  have red (a : Fin 4) : ∃ t : ℂ,∀ d,P (w i) (w i) (axis a) d=t * P (w i) (w i) (w i) d := by
    obtain ⟨c,hc⟩ := sp (axis a)
    refine ⟨c i, fun d => ?_⟩
    rw [symCD (w i) (w i) (axis a) d,hc]
    change right (w i) (w i) d (∑ j, c j • w j) = _
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, right, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · rw [symCD (w i) (w i) d (w i)]
    · intro j _ ji
      rw [symCD (w i) (w i) d (w j),cub i j (Ne.symm ji) d,mul_zero]
    · simp
  apply products
  intro a b
  obtain ⟨x,hx⟩ := red a
  obtain ⟨y,hy⟩ := red b
  have h1 := hx (axis a)
  have h2 := hx (axis b)
  have h3 := hy (w i)
  have h4 := hx (w i)
  have h5 := hy (axis b)
  rw [hollow] at h1 h5
  rw [symCD (w i) (w i) (axis a) (w i)] at h4
  rw [symCD (w i) (w i) (axis b) (w i)] at h3
  rw [h4] at h1
  rw [h3] at h2 h5
  rcases mul_eq_zero.mp h1.symm with xx|qq
  · rw [h2,xx,zero_mul]
  · rcases mul_eq_zero.mp qq with xx|qq
    · rw [h2,xx,zero_mul]
    · rw [h2,qq,mul_zero,mul_zero]

end
end PEqualNP.Outside.L_gct_230_aux
