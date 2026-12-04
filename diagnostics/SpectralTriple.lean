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

/-- The three surviving rows of an arithmetic progression impose a multiplicative
constraint whenever their coefficients are the first three singleton terms of a cube. -/
theorem singleton_progression (xs : List ℕ) (p : ℝ[X]) (x : ℝ) (u k : ℕ)
    (hx : x ≠ 0) (hk : k ≠ 0)
    (cover : ∀ j, p.coeff j ≠ 0 → j ≠ u → j ≠ u+k → j ≠ u+k+k → j ∈ xs)
    (dvd : (X-C x)^(xs.length+2) ∣ p)
    (cube : p.coeff (u+k)^2 = 3*p.coeff u*p.coeff (u+k+k))
    (nz : p.coeff u*p.coeff (u+k+k) ≠ 0) :
    3*weight xs (u+k)^2 = 4*weight xs u*weight xs (u+k+k) := by
  classical
  let v := u+k
  let w := u+k+k
  have uv : u ≠ v := by dsimp [v]; omega
  have uw : u ≠ w := by dsimp [w]; omega
  have vw : v ≠ w := by dsimp [v,w]; omega
  have rc : ∀ j, p.coeff j≠0 → j∉({v,w}:Finset ℕ) → j∈u::xs := by
    intro j h jb
    by_cases hju : j=u
    · simp [hju]
    · exact List.mem_cons_of_mem u (cover j h hju
        (fun e => jb (by simpa only [show j=v from e] using (Finset.mem_insert_self v {w})))
        (fun e => jb (by simp [show j=w from e])))
  have lc : ∀ j, p.coeff j≠0 → j∉({u,v}:Finset ℕ) → j∈w::xs := by
    intro j h jb
    by_cases hjw : j=w
    · simp [hjw]
    · exact List.mem_cons_of_mem w (cover j h
        (fun e => jb (by simp [e]))
        (fun e => jb (by simp [show j=v from e])) hjw)
  have r := physical_row (u::xs) p x {v,w} rc (by simpa using dvd)
  have l := physical_row (w::xs) p x {u,v} lc (by simpa using dvd)
  let A := weight xs u * p.coeff u*x^u
  let B := weight xs v * p.coeff v*x^v
  let D := weight xs w * p.coeff w*x^w
  have rr : ((v:ℝ)-(u:ℝ))*B + ((w:ℝ)-(u:ℝ))*D=0 := by
    simpa [weight,B,D,vw,mul_assoc] using r
  have ll : ((u:ℝ)-(w:ℝ))*A + ((v:ℝ)-(w:ℝ))*B=0 := by
    simpa [weight,A,B,uv,mul_assoc] using l
  have ev : (v:ℝ)=(u:ℝ)+k := by simp [v]
  have ew : (w:ℝ)=(u:ℝ)+k+k := by simp [w]
  rw [ev,ew] at rr ll
  have nk : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have r' : B+2*D=0 := (mul_eq_zero.mp (show (k:ℝ)*(B+2*D)=0 by linear_combination rr)).resolve_left nk
  have l' : 2*A+B=0 := (mul_eq_zero.mp (show (k:ℝ)*(2*A+B)=0 by linear_combination -ll)).resolve_left nk
  have hb : B^2=4*A*D := by
    have ax : A=D := by linarith
    have bx : B= -2*D := by linarith
    rw [ax,bx]; ring
  have pw : (x^v)^2=x^u*x^w := by rw [←pow_mul,←pow_add]; congr 1; dsimp [v,w]; omega
  have core : (weight xs v*p.coeff v)^2=4*(weight xs u*p.coeff u)*(weight xs w*p.coeff w) := by
    apply mul_right_cancel₀ (show x^u*x^w≠0 from mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hx))
    dsimp [B,A,D] at hb
    rw [mul_pow,pw] at hb
    linear_combination hb
  apply mul_right_cancel₀ nz
  calc
    (3*weight xs v^2)*(p.coeff u*p.coeff w) = (weight xs v*p.coeff v)^2 := by
      rw [mul_pow,show p.coeff v^2=3*p.coeff u*p.coeff w from cube]; ring
    _ = _ := by rw [core]; ring

end PEqualNP.Outside.L_gct_237.Spectral
