import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_238_Macaulay
open scoped BigOperators

/-- A nonzero residue determinant certifies zero real kernel of an integral matrix. -/
theorem descent {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (modular : (A.map (Int.castRingHom (ZMod 3))).det ≠ 0)
    (v : I → ℝ) (van : (A.map (Int.castRingHom ℝ)).mulVec v = 0) : v=0 := by
  have dn : A.det ≠ 0 := by
    intro h
    apply modular
    have eq := (Int.castRingHom (ZMod 3)).map_det A
    rw [h,map_zero] at eq
    exact eq.symm
  have realNonzero : (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have eq : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det A).symm
    rw [eq]
    exact_mod_cast dn
  by_contra nonzero
  exact realNonzero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,nonzero,van⟩)

/-- A row of a Macaulay matrix may have many terms at the same monomial.
The hypothesis is the evaluated integral row before collecting those terms. -/
theorem dividedRows {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (next : I → T → I) (w : I → T → ℤ) (v : I → ℝ)
    (rows : ∀ i, v i + 3 * ∑ t, (w i t : ℝ) * v (next i t)=0) : v=0 := by
  classical
  let A : Matrix I I ℤ := fun i j =>
    (if i=j then 1 else 0) + 3 * ∑ t, if next i t=j then w i t else 0
  have modA : A.map (Int.castRingHom (ZMod 3)) = 1 := by
    ext i j
    change ((A i j : ℤ) : ZMod 3) = (1 : Matrix I I (ZMod 3)) i j
    by_cases h : i=j <;> simp [A, Matrix.one_apply, h]
  apply descent A (by rw [modA,Matrix.det_one]; exact one_ne_zero) v
  funext i
  change (∑ j, ((A i j : ℤ):ℝ) * v j) = 0
  calc
    _ = v i + 3 * ∑ j, ∑ t, if next i t=j then (w i t : ℝ)*v j else 0 := by
      simp [A, apply_ite (fun z : ℤ => (z : ℝ)), add_mul, Finset.sum_add_distrib, mul_assoc,
        Finset.sum_mul, Finset.mul_sum, ite_mul]
    _ = _ := by rw [Finset.sum_comm]; simpa using rows i

end PEqualNP.Outside.L_gct_238_Macaulay
namespace PEqualNP.Outside.L_gct_238_Macaulay
open scoped BigOperators

abbrev Mon (n k : ℕ) := {a : Fin n → ℕ // ∑ j, a j = k}

noncomputable instance monFintype (n k : ℕ) : Fintype (Mon n k) := by
  classical
  let pack : Mon n k → (Fin n → Fin (k+1)) := fun a j =>
    ⟨a.val j, by
      have le : a.val j ≤ ∑ i, a.val i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (a.val i)) (Finset.mem_univ j)
      have sm := a.property
      omega⟩
  have inj : Function.Injective pack := by
    intro a b e
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun e i)
  letI : Finite (Mon n k) := Finite.of_injective pack inj
  exact Fintype.ofFinite _

def monval {n : ℕ} (x : Fin n → ℝ) (a : Fin n → ℕ) : ℝ := ∏ j, x j ^ a j

theorem monval_add {n : ℕ} (x : Fin n → ℝ) (a b : Fin n → ℕ) :
    monval x (fun j => a j + b j) = monval x a * monval x b := by
  simp only [monval, pow_add, Finset.prod_mul_distrib]

def singleExp {n : ℕ} (j : Fin n) (k : ℕ) : Mon n k :=
  ⟨fun t => if t=j then k else 0, by simp⟩

theorem monval_single {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (k : ℕ) :
    monval x (singleExp j k).val = x j ^ k := by
  classical
  unfold monval
  rw [Finset.prod_eq_single j]
  · simp [singleExp]
  · intro b _ h
    simp [singleExp,h]
  · simp

theorem divisible_cube {n : ℕ} (a : Mon n (2*n+1)) : ∃ j, 3 ≤ a.val j := by
  by_contra! allSmall
  have le : ∑ i, a.val i ≤ ∑ _i : Fin n, 2 :=
    Finset.sum_le_sum (fun i _ => by have := allSmall i; omega)
  have total := a.property
  simp at le
  omega

def leftover {n k : ℕ} (a : Mon n k) (j : Fin n) (t : Fin n) :=
  a.val t - (singleExp j 3).val t

theorem recover {n k : ℕ} (a : Mon n k) (j : Fin n) (hj : 3 ≤ a.val j) :
    (fun t => leftover a j t + (singleExp j 3).val t) = a.val := by
  funext t
  by_cases e : t=j
  · subst t
    simpa [leftover,singleExp] using Nat.sub_add_cancel hj
  · simp [leftover,singleExp,e]

def replaceCube {n k : ℕ} (a : Mon n k) (j : Fin n) (hj : 3 ≤ a.val j)
    (q : Mon n 3) : Mon n k :=
  ⟨fun t => leftover a j t + q.val t, by
    calc
      _ = (∑ t, leftover a j t) + 3 := by rw [Finset.sum_add_distrib,q.property]
      _ = ∑ t, (leftover a j t + (singleExp j 3).val t) := by
        rw [Finset.sum_add_distrib,(singleExp j 3).property]
      _ = k := by rw [recover a j hj]; exact a.property⟩

/-- Integral homogeneous cubics whose diagonal coefficients reduce to independent cubes
have no nonzero real common zero. No coefficient bound or enumeration is required. -/
theorem pureCubes {n : ℕ} (w : Fin n → Mon n 3 → ℤ) (x : Fin n → ℝ)
    (eqs : ∀ i, x i ^ 3 + 3 * ∑ q : Mon n 3, (w i q : ℝ)*monval x q.val = 0) :
    ∀ i, x i = 0 := by
  classical
  let pick (m : Mon n (2*n+1)) := Classical.choose (divisible_cube m)
  have fits (m : Mon n (2*n+1)) : 3 ≤ m.val (pick m) := Classical.choose_spec (divisible_cube m)
  let dest (m : Mon n (2*n+1)) (q : Mon n 3) := replaceCube m (pick m) (fits m) q
  have evalDest (m : Mon n (2*n+1)) (q : Mon n 3) :
      monval x (dest m q).val = monval x (leftover m (pick m)) * monval x q.val :=
    monval_add _ _ _
  have evalSrc (m : Mon n (2*n+1)) :
      monval x m.val = monval x (leftover m (pick m)) * x (pick m)^3 := by
    rw [← monval_single x (pick m) 3, ← monval_add, recover m (pick m) (fits m)]
  have rows (m : Mon n (2*n+1)) :
      monval x m.val + 3 * ∑ q : Mon n 3, (w (pick m) q : ℝ)*monval x (dest m q).val = 0 := by
    simp_rw [evalDest]
    rw [evalSrc]
    have factor : (∑ q : Mon n 3, (w (pick m) q : ℝ) *
      (monval x (leftover m (pick m)) * monval x q.val)) =
      monval x (leftover m (pick m)) * ∑ q : Mon n 3, (w (pick m) q : ℝ)*monval x q.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [factor]
    linear_combination monval x (leftover m (pick m)) * eqs (pick m)
  have allZero := dividedRows dest (fun m q => w (pick m) q) (fun m => monval x m.val) rows
  intro i
  have z := congrFun allZero (singleExp i (2*n+1))
  change monval x (singleExp i (2*n+1)).val = 0 at z
  rw [monval_single] at z
  by_contra nonzero
  exact pow_ne_zero _ nonzero z
end PEqualNP.Outside.L_gct_238_Macaulay
