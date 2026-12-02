import PEqualNP.Defs

-- Rational certificates for the trinomials of exponent width five.
noncomputable section
namespace PEqualNP.Outside.L_gct_236.Width
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def exponents : Array (Array Nat) := #[#[0, 1, 2, 2, 3, 4, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 3, 5, 7, 9], #[0, 1, 4, 2, 5, 8, 3, 6, 9, 12], #[0, 1, 5, 2, 6, 10, 3, 7, 11, 15], #[0, 2, 3, 4, 5, 6, 6, 7, 8, 9], #[0, 2, 4, 4, 6, 8, 6, 8, 10, 12], #[0, 2, 5, 4, 7, 10, 6, 9, 12, 15], #[0, 3, 4, 6, 7, 8, 9, 10, 11, 12], #[0, 3, 5, 6, 8, 10, 9, 11, 13, 15], #[0, 4, 5, 8, 9, 10, 12, 13, 14, 15], #[3, 4, 5, 5, 6, 7, 6, 7, 8, 9], #[3, 4, 6, 5, 7, 9, 6, 8, 10, 12], #[3, 4, 7, 5, 8, 11, 6, 9, 12, 15], #[3, 5, 6, 7, 8, 9, 9, 10, 11, 12], #[3, 5, 7, 7, 9, 11, 9, 11, 13, 15], #[3, 6, 7, 9, 10, 11, 12, 13, 14, 15], #[6, 7, 8, 8, 9, 10, 9, 10, 11, 12], #[6, 7, 9, 8, 10, 12, 9, 11, 13, 15], #[6, 8, 9, 10, 11, 12, 12, 13, 14, 15], #[9, 10, 11, 11, 12, 13, 12, 13, 14, 15]]
def weights : Array Nat := #[1, 3, 3, 3, 6, 3, 1, 3, 3, 1]
def desired : Array ℝ := #[(-1), 15, (-105), 455, (-1365), 3003, (-5005), 6435, (-6435), 5005, (-3003), 1365, (-455), 105, (-15), 1]
def rels : Array (Nat × Nat × Nat × Nat) := #[(0, 3, 1, 1), (0, 4, 1, 2), (0, 5, 2, 2), (0, 6, 1, 3), (0, 7, 1, 4), (0, 7, 2, 3), (0, 8, 1, 5), (0, 8, 2, 4), (0, 9, 2, 5), (1, 6, 3, 3), (1, 7, 2, 6), (1, 7, 3, 4), (1, 8, 2, 7), (1, 8, 3, 5), (1, 8, 4, 4), (1, 9, 2, 8), (1, 9, 4, 5), (2, 9, 5, 5), (3, 7, 4, 6), (3, 8, 4, 7), (3, 8, 5, 6), (3, 9, 4, 8), (3, 9, 5, 7), (4, 9, 5, 8), (6, 8, 7, 7), (6, 9, 7, 8), (7, 9, 8, 8), (10, 13, 11, 11), (10, 14, 11, 12), (10, 15, 12, 12), (10, 16, 11, 13), (10, 17, 11, 14), (10, 17, 12, 13), (10, 18, 11, 15), (10, 18, 12, 14), (10, 19, 12, 15), (11, 16, 13, 13), (11, 17, 12, 16), (11, 17, 13, 14), (11, 18, 12, 17), (11, 18, 13, 15), (11, 18, 14, 14), (11, 19, 12, 18), (11, 19, 14, 15), (12, 19, 15, 15), (13, 17, 14, 16), (13, 18, 14, 17), (13, 18, 15, 16), (13, 19, 14, 18), (13, 19, 15, 17), (14, 19, 15, 18), (16, 18, 17, 17), (16, 19, 17, 18), (17, 19, 18, 18), (20, 23, 21, 21), (20, 24, 21, 22), (20, 25, 22, 22), (20, 26, 21, 23), (20, 27, 21, 24), (20, 27, 22, 23), (20, 28, 21, 25), (20, 28, 22, 24), (20, 29, 22, 25), (21, 26, 23, 23), (21, 27, 22, 26), (21, 27, 23, 24), (21, 28, 22, 27), (21, 28, 23, 25), (21, 28, 24, 24), (21, 29, 22, 28), (21, 29, 24, 25), (22, 29, 25, 25), (23, 27, 24, 26), (23, 28, 24, 27), (23, 28, 25, 26), (23, 29, 24, 28), (23, 29, 25, 27), (24, 29, 25, 28), (26, 28, 27, 27), (26, 29, 27, 28), (27, 29, 28, 28)]
def shore (a b c k : Nat) := if k<10 then a else if k<20 then b else c
def degree (a b c k : Nat) : Nat := (exponents[shore a b c k]!)[k%10]!
def termRow (a b c e : Nat) : List (Nat × Nat) := (List.range 30).filterMap fun k =>
  if degree a b c k = e then some (k,weights[k%10]!) else none
def weighted (v : Nat → ℝ) : List (Nat × Nat) → ℝ
  | [] => 0
  | (i,n)::tail => (n:ℝ)*v i + weighted v tail
def Agrees (a b c : Nat) (v : Nat → ℝ) : Prop :=
  ∀ e : Fin 16, weighted v (termRow a b c e.val) = desired[e.val]!
def Cubical (v : Nat → ℝ) : Prop := ∀ j : Fin 81,
  let r := rels[j.val]!
  v r.1 * v r.2.1 - v r.2.2.1 * v r.2.2.2 = 0


open Polynomial
abbrev P := ℝ[X]
def profile : Array (Array Nat) := #[#[0, 1, 2], #[0, 1, 3], #[0, 1, 4], #[0, 1, 5], #[0, 2, 3], #[0, 2, 4], #[0, 2, 5], #[0, 3, 4], #[0, 3, 5], #[0, 4, 5], #[1, 2, 3], #[1, 2, 4], #[1, 2, 5], #[1, 3, 4], #[1, 3, 5], #[1, 4, 5], #[2, 3, 4], #[2, 3, 5], #[2, 4, 5], #[3, 4, 5]]
noncomputable def input (j : Nat) (z : Nat → ℝ) : P :=
  C (z 0)*X^(profile[j]!)[0]! + C (z 1)*X^(profile[j]!)[1]! + C (z 2)*X^(profile[j]!)[2]!
noncomputable def form (a b c : Fin 20) (s : Nat → ℝ) (v : Nat → Nat → ℝ) : P :=
  C (s 0)*(input a.val (v 0))^3 + C (s 1)*(input b.val (v 1))^3 + C (s 2)*(input c.val (v 2))^3

private theorem degrees : ∀j : Fin 20, ∀k : Fin 3,(profile[j.val]!)[k.val]! ≤ 5 := by decide +kernel

theorem inputBound (a : Fin 20) (v : Nat → ℝ) : (input a.val v).natDegree ≤ 5 := by
  have term (k : Fin 3) : (C (v k.val)*X^(profile[a.val]!)[k.val]! : P).natDegree ≤ 5 :=
    natDegree_mul_le.trans (by simpa using degrees a k)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (term 0) (term 1))) (term 2))

theorem formBound (a b c : Fin 20) (s : Nat → ℝ) (v : Nat → Nat → ℝ) : (form a b c s v).natDegree ≤ 15 := by
  have term (j : Fin 20) (k : Nat) : (C (s k)*(input j.val (v k))^3).natDegree ≤ 15 := by
    apply natDegree_mul_le.trans
    have low := inputBound j (v k)
    simp only [natDegree_C,zero_add,natDegree_pow]
    omega
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (term a 0) (term b 1))) (term c 2))

theorem highPure (p : P) (x : ℝ) (nz : p ≠ 0) (small : p.natDegree ≤ 15)
    (order : 15 ≤ rootMultiplicity x p) : ∃k : ℝ, k ≠ 0 ∧ p=C k*(X-C x)^15 := by
  obtain ⟨q,hq⟩ := (le_rootMultiplicity_iff nz).mp order
  have qnz : q≠0 := by intro z; simp [hq,z] at nz
  have pn : (X-C x : P)^15 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero x)
  rw [hq,natDegree_mul pn qnz,natDegree_pow,natDegree_X_sub_C] at small
  have deg : q.natDegree=0 := by omega
  have hC : q=C (q.coeff 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n => rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_C]; simp
  refine ⟨q.coeff 0,?_,?_⟩
  · intro h
    apply qnz
    simpa [h] using hC
  · calc p = (X-C x)^15 * q := hq
         _ = C (q.coeff 0) * (X-C x)^15 := by rw [mul_comm]; exact congrArg (· * (X-C x)^15) hC

theorem inputScale (a : Fin 20) (v : Nat → ℝ) (x : ℝ) :
   (input a.val v).comp (C x*X) = input a.val (fun k => v k*x^(profile[a.val]!)[k]!) := by
  simp [input,add_comp,mul_comp,pow_comp,mul_pow,map_mul,map_pow,mul_assoc]

theorem normalizedBound (a b c : Fin 20) (s : Nat → ℝ) (v : Nat → Nat → ℝ)
    (clear : ∀t z, form a b c t z ≠ (X-C 1)^15) (x : ℝ) (pos : 0 < x)
    (nz : form a b c s v≠0) : rootMultiplicity x (form a b c s v) ≤ 14 := by
  by_contra! high
  obtain ⟨k,knz,hk⟩ := highPure _ x nz (formBound a b c s v) (by omega)
  let d := k*x^15
  have dn : d ≠ 0 := mul_ne_zero knz (pow_ne_zero _ pos.ne')
  let xs (j : Fin 20) (n i : Nat) := v n i*x^(profile[j.val]!)[i]!
  let z : Nat → Nat → ℝ := fun n => if n=0 then xs a 0 else if n=1 then xs b 1 else xs c 2
  let t (j : Nat) := d⁻¹*s j
  apply clear t z
  have eq := congrArg (fun p : P => p.comp (C x*X)) hk
  change (form a b c s v).comp (C x*X) = (C k*(X-C x)^15).comp (C x*X) at eq
  simp only [form,add_comp,mul_comp,pow_comp,C_comp,inputScale,sub_comp,X_comp] at eq
  have eqR : C k*(C x*X-C x)^15 = C d*(X-C 1)^15 := by
    have factor : C x*X-C x = C x*(X-C 1) := by simp [mul_sub]
    rw [factor,mul_pow]
    simp [d,map_mul,map_pow,mul_assoc]
  rw [eqR] at eq
  change C (t 0)*(input a.val (z 0))^3 + C (t 1)*(input b.val (z 1))^3 + C (t 2)*(input c.val (z 2))^3 = _
  simp [t,z,xs,map_mul]
  have unit : (C d⁻¹ : P)*C d=1 := by rw [← map_mul,inv_mul_cancel₀ dn,map_one]
  rw [map_one] at eq
  linear_combination C d⁻¹ * eq + (X-1)^15 * unit

end PEqualNP.Outside.L_gct_236.Width
