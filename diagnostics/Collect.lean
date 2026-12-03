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
    rw [← RingHom.map_det, h, map_zero]
  have realNonzero : (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
    rw [← RingHom.map_det]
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
    by_cases h : i=j <;> simp [A, Matrix.map_apply, Matrix.one_apply, h]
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
    simp only [leftover,singleExp,if_pos rfl]
    omega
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
namespace PEqualNP.Outside.L_gct_238_Macaulay
open scoped BigOperators
abbrev F3 := ZMod 3

theorem pureIndex {n : ℕ} : Function.Injective (fun i : Fin n => singleExp i 3) := by
  intro i j h
  by_contra ne
  have v := congrArg (fun a : Mon n 3 => a.val i) h
  simp [singleExp,ne] at v

/-- Row coefficients of a modular left inverse, described without basis conversion. -/
theorem preimageRows {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix J (Fin n) F3) (hi : Function.Injective B.mulVec) :
    ∃ W : Matrix (Fin n) J F3, ∀ i j, ∑ k, W i k * B k j = if i=j then 1 else 0 := by
  classical
  have ker : LinearMap.ker B.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr (show Function.Injective B.mulVecLin from hi)
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective B.mulVecLin ker
  refine ⟨fun i k => p (Pi.single k 1) i,?_⟩
  intro i j
  have image : B.mulVecLin (Pi.single j 1) = (fun k => B k j) := by
    funext k
    simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  have fixed : p (fun k => B k j) = Pi.single j 1 := by
    rw [←image]
    exact LinearMap.congr_fun hp _
  have basis : (fun k => B k j) = ∑ k, B k j • (Pi.single k 1 : J → F3) := by
    funext k
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,eq_comm]
  rw [basis] at fixed
  have e := congrFun fixed i
  simpa [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_comm,eq_comm] using e

/-- A signed integral cubic jet system reducing to an injective matrix on the pure
cube columns, and to zero on mixed columns, has only the zero real solution. -/
theorem cubicJetDescent {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (A : J → Mon n 3 → ℤ) (B : Matrix J (Fin n) F3)
    (pure : ∀ k i, (A k (singleExp i 3) : F3)=B k i)
    (mixed : ∀ k q, (∀ i, q ≠ singleExp i 3) → (A k q : F3)=0)
    (injective : Function.Injective B.mulVec) (x : Fin n → ℝ)
    (eqs : ∀ k, ∑ q : Mon n 3, (A k q : ℝ)*monval x q.val = 0) :
    ∀ i, x i=0 := by
  classical
  obtain ⟨W,hw⟩ := preimageRows B injective
  let w (i : Fin n) (k : J) : ℤ := (W i k).val
  have reduces (i k) : (w i k : F3)=W i k := by simp [w]
  let c (i : Fin n) (q : Mon n 3) : ℤ := ∑ k, w i k*A k q
  let delta (i : Fin n) (q : Mon n 3) : ℤ := if q=singleExp i 3 then 1 else 0
  have modular (i q) : (c i q : F3)=(delta i q : F3) := by
    by_cases hit : ∃ j, q=singleExp j 3
    · obtain ⟨j,rfl⟩ := hit
      simp only [c,Int.cast_sum,Int.cast_mul,reduces,pure,hw]
      by_cases e : i=j
      · subst j; simp [delta]
      · have d : singleExp j 3 ≠ singleExp i 3 := fun h => e (pureIndex h).symm
        simp [delta,e,d]
    · have hq : ∀ j,q ≠ singleExp j 3 := by simpa using hit
      simp [c,reduces,mixed _ _ hq,delta,hq]
  have divides (i q) : (3:ℤ) ∣ c i q-delta i q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,modular,sub_self]
  choose coeff hcoeff using divides
  apply pureCubes coeff x
  intro i
  have sumzero : ∑ q : Mon n 3, (c i q : ℝ)*monval x q.val=0 := by
    calc
      _ = ∑ q : Mon n 3, ∑ k, ((w i k : ℝ)*(A k q : ℝ))*monval x q.val := by
        simp [c,Finset.sum_mul]
      _ = ∑ k, (w i k : ℝ)*(∑ q : Mon n 3, (A k q : ℝ)*monval x q.val) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum,mul_assoc]
      _ = 0 := by simp [eqs]
  have coeffs (q) : (c i q : ℝ)=(delta i q : ℝ)+3*(coeff i q : ℝ) := by
    have h : c i q = delta i q+3*coeff i q := by linarith [hcoeff i q]
    exact_mod_cast h
  simp_rw [coeffs,add_mul] at sumzero
  rw [Finset.sum_add_distrib] at sumzero
  have main : (∑ q : Mon n 3, (delta i q : ℝ)*monval x q.val)=x i^3 := by
    rw [Finset.sum_eq_single (singleExp i 3)]
    · simp [delta,monval_single]
    · intro b _ hb; simp [delta,hb]
    · simp
  rw [main] at sumzero
  simpa only [Finset.mul_sum,mul_assoc] using sumzero

end PEqualNP.Outside.L_gct_238_Macaulay
namespace PEqualNP.Outside.L_gct_238_Macaulay
open scoped BigOperators

noncomputable def coeffAt {I T : Type*} [Fintype T] [DecidableEq I] (z : T → I) (b : T → ℤ) (i : I) : ℤ :=
  ∑ t, if z t=i then b t else 0

theorem collect {I T : Type*} [Fintype T] [Fintype I] [DecidableEq I]
    (z : T → I) (b : T → ℤ) (v : I → ℝ) :
    (∑ i, (coeffAt z b i : ℝ)*v i)=∑ t, (b t : ℝ)*v (z t) := by
  classical
  simp only [coeffAt,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [apply_ite,ite_mul]

theorem grouped {n : Nat} {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T]
    (a : J → Fin n → ℤ) (b : J → T → ℤ) (index : T → Mon n 3)
    (B : Matrix J (Fin n) F3) (red : ∀ k i, (a k i : F3)=B k i)
    (inj : Function.Injective B.mulVec) (x : Fin n → ℝ)
    (rows : ∀ k, ∑ i, (a k i : ℝ)*(x i)^3 + 3*∑ t, (b k t : ℝ)*monval x (index t).val=0) :
    ∀ i, x i=0 := by
  classical
  let A (k : J) (q : Mon n 3) : ℤ :=
    coeffAt (fun i : Fin n=>singleExp i 3) (a k) q + 3*coeffAt index (b k) q
  apply cubicJetDescent A B _ _ inj x
  · intro k i
    simp [A,coeffAt,pureIndex.eq_iff,red]
  · intro k q mixed
    have off (i : Fin n) : singleExp i 3 ≠ q := Ne.symm (mixed i)
    simp [A,coeffAt,off]
  · intro k
    have split : ∀ q : Mon n 3,
        (A k q : ℝ)*monval x q.val =
        (coeffAt (fun i : Fin n=>singleExp i 3) (a k) q : ℝ)*monval x q.val +
          3*((coeffAt index (b k) q : ℝ)*monval x q.val) := by
      intro q
      simp [A,add_mul,mul_assoc]
    simp only [split,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [collect (fun i : Fin n=>singleExp i 3) (a k) (fun q=>monval x q.val),
      collect index (b k) (fun q=>monval x q.val)]
    simpa only [monval_single] using rows k

def triple {n : Nat} (i j k : Fin n) : Mon n 3 :=
  ⟨fun a => (singleExp i 1).val a + (singleExp j 1).val a + (singleExp k 1).val a,by
    simp only [Finset.sum_add_distrib,(singleExp i 1).property,(singleExp j 1).property,(singleExp k 1).property]⟩
theorem monval_triple {n : Nat} (x : Fin n→ℝ) (i j k : Fin n) :
    monval x (triple i j k).val=x i*x j*x k := by
  change monval x (fun a=>((singleExp i 1).val a+(singleExp j 1).val a)+(singleExp k 1).val a)=_
  rw [monval_add,monval_add,monval_single,monval_single,monval_single]
  simp

end PEqualNP.Outside.L_gct_238_Macaulay
