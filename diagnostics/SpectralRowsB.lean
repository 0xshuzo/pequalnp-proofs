import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_237.Spectral
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

noncomputable def kill (a : ℕ) (p : K[X]) : K[X] := X * derivative p - C (a : K) * p

theorem killCoeff (p : K[X]) (a j : ℕ) :
    (kill a p).coeff j = ((j:K) - (a:K))*p.coeff j := by
  cases j with
  | zero => simp [kill]
  | succ j =>
    simp only [kill,coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul]
    push_cast
    ring

theorem step (p : K[X]) (x : K) (a k : ℕ)
    (h : (X-C x)^(k+1) ∣ p) : (X-C x)^k ∣ kill a p := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨X*(C (((k+1:ℕ):K))*q + (X-C x)*derivative q) - C (a:K)*(X-C x)*q,?_⟩
  unfold kill
  rw [derivative_mul,derivative_pow]
  simp only [Nat.add_sub_cancel,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,pow_succ]
  ring


noncomputable def applyList (xs : List ℕ) (p : ℝ[X]) : ℝ[X] :=
  match xs with
  | [] => p
  | a :: ys => applyList ys (kill a p)

noncomputable def weight (xs : List ℕ) (j : ℕ) : ℝ := ((xs.map fun (a:ℕ) => (j:ℝ)-(a:ℝ))).prod

theorem apply_coeff (xs : List ℕ) (p : ℝ[X]) (j : ℕ) :
    (applyList xs p).coeff j = weight xs j * p.coeff j := by
  induction xs generalizing p with
  | nil => simp [applyList,weight]
  | cons a xs ih =>
    rw [applyList,ih,killCoeff]
    simp only [weight,List.map_cons,List.prod_cons]
    ring

theorem weight_mem (xs : List ℕ) (j : ℕ) (hj : j ∈ xs) : weight xs j = 0 := by
  induction xs with
  | nil => simp at hj
  | cons a xs ih =>
    rcases List.mem_cons.mp hj with h|h
    · subst a
      simp [weight]
    · have h' := ih h
      change ((j:ℝ)-(a:ℝ))*weight xs j=0
      rw [h',mul_zero]

theorem power_list (xs : List ℕ) (p : ℝ[X]) (x : ℝ)
    (h : (X-C x)^(xs.length+1) ∣ p) : X-C x ∣ applyList xs p := by
  induction xs generalizing p with
  | nil => simpa [applyList] using h
  | cons a xs ih =>
    apply ih
    apply step p x a (xs.length+1)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h


theorem coefficient_bank (S : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ S, C (w i)*X^i).coeff j = if j∈S then w j else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha,coeff_add,coeff_C_mul_X_pow,ih]
    by_cases h : j=a
    · subst j
      simp [ha]
    · simp [h, Ne.symm h]

/-- Every retained coefficient row used in the sparse-cube reconstruction follows from
physical divisibility; the surviving support S may have any size. -/
theorem physical_row (xs : List ℕ) (p : ℝ[X]) (x : ℝ) (S : Finset ℕ)
    (cover : ∀ j, p.coeff j≠0 → j∉S → j∈xs)
    (dvd : (X-C x)^(xs.length+1) ∣ p) :
    ∑ j ∈ S, weight xs j * p.coeff j * x^j = 0 := by
  classical
  have rep : applyList xs p = ∑ i ∈ S, C (weight xs i*p.coeff i)*X^i := by
    ext j
    rw [apply_coeff,coefficient_bank S (fun i => weight xs i * p.coeff i)]
    by_cases mem : j∈S
    · simp [mem]
    by_cases z : p.coeff j=0
    · simp [mem,z]
    · simp [mem,weight_mem xs j (cover j z mem)]
  obtain ⟨q,hq⟩ := power_list xs p x dvd
  have hz := congrArg (Polynomial.eval x) (rep.symm.trans hq)
  simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_sub,sub_self,zero_mul] using hz

theorem row_of_order (xs : List ℕ) (p : ℝ[X]) (x : ℝ) (S : Finset ℕ)
    (cover : ∀ j, p.coeff j≠0 → j∉S → j∈xs)
    (h : xs.length+1 ≤ rootMultiplicity x p) :
    ∑ j ∈ S, weight xs j * p.coeff j * x^j = 0 :=
  physical_row xs p x S cover ((pow_dvd_pow (X-C x) h).trans (pow_rootMultiplicity_dvd p x))

end PEqualNP.Outside.L_gct_237.Spectral
