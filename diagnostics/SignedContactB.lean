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



/-- Expansion in a supplied polynomial bank, including collisions between modes. -/
noncomputable def bank : List (ℕ × ℝ) → ℝ[X]
  | [] => 0
  | (e,c)::t => C c * X^e + bank t
theorem killBank (xs : List ℕ) (ts : List (ℕ × ℝ)) :
    applyList xs (bank ts) = bank (ts.map fun q=>(q.1,weight xs q.1*q.2)) := by
  induction ts with
  | nil =>
    ext j
    simp [bank,apply_coeff]
  | cons q ts ih =>
    obtain ⟨e,c⟩:=q
    ext j
    rw [apply_coeff]
    have h := congrArg (fun p:ℝ[X]=>p.coeff j) ih
    simp only [apply_coeff] at h
    simp only [List.map_cons,bank,coeff_add,coeff_C_mul_X_pow]
    by_cases hj : j=e
    · subst j; simp [h,mul_add]
    · simp [hj,Ne.symm hj,h]
theorem evalBank (ts : List (ℕ × ℝ)) (x:ℝ) :
    (bank ts).eval x=(ts.map fun q=>q.2*x^q.1).sum := by
  induction ts with
  | nil => simp [bank]
  | cons q ts ih =>
    obtain ⟨e,c⟩:=q
    simp [bank,ih]
theorem rowBank (xs : List ℕ) (ts : List (ℕ × ℝ)) (x:ℝ)
    (h : xs.length+1≤rootMultiplicity x (bank ts)) :
    (ts.map fun q=>weight xs q.1 * q.2*x^q.1).sum=0 := by
  have dvd := power_list xs (bank ts) x ((pow_dvd_pow (X-C x) h).trans (pow_rootMultiplicity_dvd _ x))
  obtain ⟨b,hb⟩:=dvd
  have hz:=congrArg (Polynomial.eval x) hb
  rw [killBank,evalBank] at hz
  simpa [List.map_map,Function.comp_def] using hz
end PEqualNP.Outside.L_gct_237.Spectral
namespace PEqualNP.Outside.L_gct_237.SignedContact
open Polynomial PEqualNP.Outside.L_gct_237.Spectral
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3500000
noncomputable def terms (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : List (ℕ × ℝ) := [(0, (-1:ℝ)*a0^3),
  (1, (3:ℝ)*a0^2*a1),
  (2, (3:ℝ)*a0^2*a2),
  (2, (-3:ℝ)*a0*a1^2),
  (3, (-6:ℝ)*a0*a1*a2),
  (3, (1:ℝ)*a1^3),
  (3, (-1:ℝ)*a3^3),
  (3, (1:ℝ)*a6^3),
  (4, (-3:ℝ)*a0*a2^2),
  (4, (3:ℝ)*a1^2*a2),
  (5, (3:ℝ)*a1*a2^2),
  (6, (1:ℝ)*a2^3),
  (6, (3:ℝ)*a3^2*a4),
  (7, (-3:ℝ)*a3^2*a5),
  (7, (3:ℝ)*a6^2*a7),
  (8, (3:ℝ)*a6^2*a8),
  (9, (-3:ℝ)*a3*a4^2),
  (10, (6:ℝ)*a3*a4*a5),
  (11, (-3:ℝ)*a3*a5^2),
  (11, (3:ℝ)*a6*a7^2),
  (12, (1:ℝ)*a4^3),
  (12, (6:ℝ)*a6*a7*a8),
  (13, (-3:ℝ)*a4^2*a5),
  (13, (3:ℝ)*a6*a8^2),
  (14, (3:ℝ)*a4*a5^2),
  (15, (-1:ℝ)*a5^3),
  (15, (1:ℝ)*a7^3),
  (16, (3:ℝ)*a7^2*a8),
  (17, (3:ℝ)*a7*a8^2),
  (18, (1:ℝ)*a8^3)]
noncomputable def output (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : ℝ[X] := ((-C a0)*X^0+C a1*X^1+C a2*X^2)^3+((-C a3)*X^1+C a4*X^4+(-C a5)*X^5)^3+(C a6*X^1+C a7*X^5+C a8*X^6)^3
theorem expand (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : output a0 a1 a2 a3 a4 a5 a6 a7 a8 = bank (terms a0 a1 a2 a3 a4 a5 a6 a7 a8) := by
  have h3 : C (3:ℝ) = (3:ℝ[X]) := by first | exact map_natCast _ _ | exact map_ofNat _ _ | norm_num
  have h6 : C (6:ℝ) = (6:ℝ[X]) := by first | exact map_natCast _ _ | exact map_ofNat _ _ | norm_num
  simp [output,terms,bank,map_mul,map_pow,map_neg,h3,h6]
  ring
theorem noOrder (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) {x:ℝ} (hx:0<x) (h0:0<a0) (h1:0<a1) (h2:0<a2) (h3:0<a3) (h4:0<a4) (h5:0<a5) (h6:0<a6) (h7:0<a7) (h8:0<a8) : rootMultiplicity x (output a0 a1 a2 a3 a4 a5 a6 a7 a8) ≤ 14 := by
  by_contra! hi
  rw [expand] at hi
  have row0 := rowBank ([0,1,2,3,4,5,7,8,9,10,12,13,15,16] : List ℕ) (terms a0 a1 a2 a3 a4 a5 a6 a7 a8) x (by simpa only [List.length_cons,List.length_nil] using (show 15 ≤ _ by omega))
  norm_num [weight,terms] at row0
  have nonneg0_11 : 0 ≤ a2^3*x^6 := by positivity
  have nonneg0_12 : 0 ≤ a3^2*a4*x^6 := by positivity
  have nonneg0_19 : 0 ≤ a6*a7^2*x^11 := by positivity
  have nonneg0_28 : 0 ≤ a7*a8^2*x^17 := by positivity
  have nonneg0_29 : 0 ≤ a8^3*x^18 := by positivity
  have t0 : 3003*a4*x^3 ≤ 132*a3 := by
    by_contra! z
    have v := mul_lt_mul_of_pos_right z (show 0 < a5^2*x^11 by positivity)
    nlinarith only [row0,v,nonneg0_11,nonneg0_12,nonneg0_19,nonneg0_28,nonneg0_29]
  have row1 := rowBank ([0,1,2,3,4,7,8,10,11,12,13,14,15,18] : List ℕ) (terms a0 a1 a2 a3 a4 a5 a6 a7 a8) x (by simpa only [List.length_cons,List.length_nil] using (show 15 ≤ _ by omega))
  norm_num [weight,terms] at row1
  have nonneg1_10 : 0 ≤ a1*a2^2*x^5 := by positivity
  have nonneg1_11 : 0 ≤ a2^3*x^6 := by positivity
  have nonneg1_27 : 0 ≤ a7^2*a8*x^16 := by positivity
  have nonneg1_28 : 0 ≤ a7*a8^2*x^17 := by positivity
  have t1 : 144*a3 ≤ 27*a4*x^3 := by
    by_contra! z
    have v := mul_lt_mul_of_pos_right z (show 0 < a3*a4*x^6 by positivity)
    nlinarith only [row1,v,nonneg1_10,nonneg1_11,nonneg1_27,nonneg1_28]
  nlinarith only [t0,t1,h3]
end
end PEqualNP.Outside.L_gct_237.SignedContact
