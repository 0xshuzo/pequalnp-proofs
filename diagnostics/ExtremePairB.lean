import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_236.Extreme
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

/-- At extremal multiplicity the two remaining physical coefficients satisfy the barycentric
pair identity. The other occupied exponents may be eliminated in any order. -/
theorem physical_pair (xs : List ℕ) (p : ℝ[X]) (x : ℝ) (u v : ℕ) (huv : u≠v)
    (cover : ∀ j, p.coeff j ≠ 0 → j≠u → j≠v → j∈xs)
    (dvd : (X-C x)^(xs.length+1) ∣ p) :
    weight xs u * p.coeff u * x^u + weight xs v * p.coeff v * x^v = 0 := by
  let term (j : ℕ) := C (weight xs j * p.coeff j) * X^j
  have two : applyList xs p = term u + term v := by
    ext j
    rw [apply_coeff,coeff_add]
    simp only [term,coeff_C_mul_X_pow]
    by_cases ju : j=u
    · subst j
      simp [term,coeff_C_mul_X_pow,huv,Ne.symm huv]
    by_cases jv : j=v
    · subst j
      simp [term,coeff_C_mul_X_pow,huv,Ne.symm huv]
    by_cases z : p.coeff j=0
    · simp [term,coeff_C_mul_X_pow,ju,jv,Ne.symm ju,Ne.symm jv,z]
    · have h := weight_mem xs j (cover j z ju jv)
      simp [term,coeff_C_mul_X_pow,ju,jv,Ne.symm ju,Ne.symm jv,h]
  obtain ⟨q,hq⟩ := power_list xs p x dvd
  have hz := congrArg (Polynomial.eval x) (two.symm.trans hq)
  simpa [term] using hz


def repeatedEdge {R : Type*} [CommRing R] (a b : R) : R :=
  49*a^2 + 48*a*b - 52*b^2

def separateEdges {R : Type*} [CommRing R] (a b : R) : R :=
  -1944*a^8 - 1620*a^7*b + 7358*a^6*b^2 + 2169*a^5*b^3 - 7426*a^4*b^4
  +2169*a^3*b^5 +7358*a^2*b^6 -1620*a*b^7 -1944*b^8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem repeated_residue : ∀ a b : ZMod 19, repeatedEdge a b=0 → a=0 ∧ b=0 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem separate_residue : ∀ a b : ZMod 13, separateEdges a b=0 → a=0 ∧ b=0 := by decide

theorem repeated_integer (a b : ℤ) (h : repeatedEdge a b=0) :
    (a : ZMod 19)=0 ∧ (b : ZMod 19)=0 := by
  apply repeated_residue
  apply_fun (Int.castRingHom (ZMod 19)) at h
  simpa [repeatedEdge] using h

theorem separate_integer (a b : ℤ) (h : separateEdges a b=0) :
    (a : ZMod 13)=0 ∧ (b : ZMod 13)=0 := by
  apply separate_residue
  apply_fun (Int.castRingHom (ZMod 13)) at h
  simpa [separateEdges] using h

end PEqualNP.Outside.L_gct_236.Extreme
