import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_236.BinaryRank
open scoped BigOperators

/-- A nonzero residue determinant certifies zero real kernel of an integral matrix. -/
theorem descent {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (modular : (A.map (Int.castRingHom (ZMod 2))).det ≠ 0)
    (v : I → ℝ) (van : (A.map (Int.castRingHom ℝ)).mulVec v = 0) : v=0 := by
  have dn : A.det ≠ 0 := by
    intro h
    apply modular
    have eq := (Int.castRingHom (ZMod 2)).map_det A
    rw [h,map_zero] at eq
    exact eq.symm
  have realNonzero : (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have eq : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det A).symm
    rw [eq]
    exact_mod_cast dn
  by_contra nonzero
  exact realNonzero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,nonzero,van⟩)


/-- Modulo two, all off-diagonal contributions of nondecreasing weight vanish. -/
theorem weightedRows {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (step : I → T → I) (w : I → T → ℤ) (grade : I → ℕ)
    (smaller : ∀ i t, grade (step i t) < grade i ∨ (w i t : ZMod 2)=0)
    (v : I → ℝ) (h : ∀ i, v i + ∑ t, (w i t : ℝ)*v (step i t)=0) : v=0 := by
  classical
  let A : Matrix I I ℤ := fun i j =>
    (if i=j then 1 else 0) + ∑ t, if step i t=j then w i t else 0
  have row {K : Type} [Field K] (z : I → K) (i : I) :
      (A.map (Int.castRingHom K)).mulVec z i = z i + ∑ t, (w i t : K)*z (step i t) := by
    change (∑ j, ((A i j : ℤ) : K)*z j) = _
    calc
      _ = z i + ∑ j, ∑ t, if step i t=j then (w i t : K)*z j else 0 := by
        simp [A,apply_ite (fun q : ℤ => (q : K)),add_mul,Finset.sum_add_distrib,
          Finset.sum_mul,ite_mul]
      _ = _ := by rw [Finset.sum_comm]; simp
  have dm : (A.map (Int.castRingHom (ZMod 2))).det ≠ 0 := by
    by_contra! no
    obtain ⟨z,nz,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr no
    apply nz
    funext i
    have vanish (k : ℕ) : ∀ i, grade i=k → z i=0 := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro i hi
        have eq : z i + ∑ t, (w i t : ZMod 2)*z (step i t)=0 :=
          (row (K := ZMod 2) z i).symm.trans (congrFun hz i)
        have zero : ∑ t, (w i t : ZMod 2)*z (step i t)=0 := by
          apply Finset.sum_eq_zero
          intro t _
          rcases smaller i t with lt|ev
          · rw [ih (grade (step i t)) (lt_of_lt_of_eq lt hi) (step i t) rfl,mul_zero]
          · rw [ev,zero_mul]
        simpa [zero] using eq
    exact vanish _ i rfl
  apply descent A dm v
  funext i
  exact (row (K := ℝ) v i).trans (h i)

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


def weight {n : ℕ} (p : Fin n → ℕ) (m : Fin n → ℕ) := ∑ j, p j * m j

theorem weight_add {n : ℕ} (p a b : Fin n → ℕ) :
    weight p (fun j => a j+b j) = weight p a+weight p b := by
  simp [weight,Nat.mul_add,Finset.sum_add_distrib]

/-- If nine integral jet combinations have pure-cube leading terms after reduction
modulo two, for one shared positive weight order, no nonzero real amplitudes satisfy them. -/
theorem weightedCubes {n : ℕ} (w : Fin n → Mon n 3 → ℤ) (p : Fin n → ℕ)
    (smaller : ∀ i q, weight p q.val < weight p (singleExp i 3).val ∨ (w i q : ZMod 2)=0)
    (x : Fin n → ℝ)
    (eqs : ∀ i, x i ^ 3 + ∑ q : Mon n 3, (w i q : ℝ)*monval x q.val = 0) :
    ∀ i, x i=0 := by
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
      monval x m.val + ∑ q : Mon n 3, (w (pick m) q : ℝ)*monval x (dest m q).val = 0 := by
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
  have cheap (m : Mon n (2*n+1)) (q : Mon n 3) :
      weight p (dest m q).val < weight p m.val ∨ (w (pick m) q : ZMod 2)=0 := by
    rcases smaller (pick m) q with lt|ev
    · left
      change weight p (fun t => leftover m (pick m) t + q.val t) < weight p m.val
      rw [weight_add,← recover m (pick m) (fits m),weight_add]
      omega
    · exact Or.inr ev
  have z := weightedRows dest (fun m q => w (pick m) q) (fun m => weight p m.val)
    cheap (fun m => monval x m.val) rows
  intro i
  have hz := congrFun z (singleExp i (2*n+1))
  change monval x (singleExp i (2*n+1)).val = 0 at hz
  rw [monval_single] at hz
  by_contra nz
  exact pow_ne_zero _ nz hz
end PEqualNP.Outside.L_gct_236.BinaryRank
