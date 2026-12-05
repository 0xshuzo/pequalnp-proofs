import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_236.BenchmarkRank
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
open scoped BigOperators

/-- A nonzero residue determinant certifies zero real kernel of an integral matrix. -/
theorem descent {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (modular : (A.map (Int.castRingHom (ZMod 17))).det ≠ 0)
    (v : I → ℝ) (van : (A.map (Int.castRingHom ℝ)).mulVec v = 0) : v=0 := by
  have dn : A.det ≠ 0 := by
    intro h
    apply modular
    have eq := (Int.castRingHom (ZMod 17)).map_det A
    rw [h,map_zero] at eq
    exact eq.symm
  have realNonzero : (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have eq : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det A).symm
    rw [eq]
    exact_mod_cast dn
  by_contra nonzero
  exact realNonzero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,nonzero,van⟩)


/-- Modulo seventeen, all off-diagonal contributions of nondecreasing weight vanish. -/
theorem weightedRows {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (step : I → T → I) (w : I → T → ℤ) (grade : I → ℕ)
    (smaller : ∀ i t, grade (step i t) < grade i ∨ (w i t : ZMod 17)=0)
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
  have dm : (A.map (Int.castRingHom (ZMod 17))).det ≠ 0 := by
    by_contra! no
    obtain ⟨z,nz,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr no
    apply nz
    funext i
    have vanish (k : ℕ) : ∀ i, grade i=k → z i=0 := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro i hi
        have eq : z i + ∑ t, (w i t : ZMod 17)*z (step i t)=0 :=
          (row (K := ZMod 17) z i).symm.trans (congrFun hz i)
        have zero : ∑ t, (w i t : ZMod 17)*z (step i t)=0 := by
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
modulo seventeen, for one shared positive weight order, no nonzero real amplitudes satisfy them. -/
theorem weightedCubes {n : ℕ} (w : Fin n → Mon n 3 → ℤ) (p : Fin n → ℕ)
    (smaller : ∀ i q, weight p q.val < weight p (singleExp i 3).val ∨ (w i q : ZMod 17)=0)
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
      weight p (dest m q).val < weight p m.val ∨ (w (pick m) q : ZMod 17)=0 := by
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
theorem weightedTerms {n : ℕ} {T : Type*} [Fintype T] (E : T → Mon n 3) (w : Fin n → T → ℤ) (p : Fin n → ℕ)
    (smaller : ∀ i q, weight p (E q).val < weight p (singleExp i 3).val ∨ (w i q : ZMod 17)=0)
    (x : Fin n → ℝ)
    (eqs : ∀ i, x i ^ 3 + ∑ q : T, (w i q : ℝ)*monval x (E q).val = 0) :
    ∀ i, x i=0 := by
  classical
  let pick (m : Mon n (2*n+1)) := Classical.choose (divisible_cube m)
  have fits (m : Mon n (2*n+1)) : 3 ≤ m.val (pick m) := Classical.choose_spec (divisible_cube m)
  let dest (m : Mon n (2*n+1)) (q : T) := replaceCube m (pick m) (fits m) (E q)
  have evalDest (m : Mon n (2*n+1)) (q : T) :
      monval x (dest m q).val = monval x (leftover m (pick m)) * monval x (E q).val :=
    monval_add _ _ _
  have evalSrc (m : Mon n (2*n+1)) :
      monval x m.val = monval x (leftover m (pick m)) * x (pick m)^3 := by
    rw [← monval_single x (pick m) 3, ← monval_add, recover m (pick m) (fits m)]
  have rows (m : Mon n (2*n+1)) :
      monval x m.val + ∑ q : T, (w (pick m) q : ℝ)*monval x (dest m q).val = 0 := by
    simp_rw [evalDest]
    rw [evalSrc]
    have factor : (∑ q : T, (w (pick m) q : ℝ) *
      (monval x (leftover m (pick m)) * monval x (E q).val)) =
      monval x (leftover m (pick m)) * ∑ q : T, (w (pick m) q : ℝ)*monval x (E q).val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [factor]
    linear_combination monval x (leftover m (pick m)) * eqs (pick m)
  have cheap (m : Mon n (2*n+1)) (q : T) :
      weight p (dest m q).val < weight p m.val ∨ (w (pick m) q : ZMod 17)=0 := by
    rcases smaller (pick m) q with lt|ev
    · left
      change weight p (fun t => leftover m (pick m) t + (E q).val t) < weight p m.val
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
end PEqualNP.Outside.L_gct_236.BenchmarkRank
namespace PEqualNP.Outside.L_gct_236.BenchmarkTable
open Polynomial
open scoped BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4800000

theorem period (n k : ℕ) (hk : k<17) :
    (((n+17).choose k : ℕ) : ZMod 17) = (n.choose k : ℕ) := by
  induction n generalizing k with
  | zero =>
    interval_cases k <;> decide
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      change (((n+17+1).choose (k+1) : ℕ) : ZMod 17) = ((n+1).choose (k+1) : ℕ)
      rw [Nat.choose_succ_succ (n+17) k,Nat.choose_succ_succ n k]
      push_cast
      rw [ih k (by omega),ih (k+1) hk]

theorem residue (n k : ℕ) (hk : k<17) :
    (n.choose k : ZMod 17) = ((n%17).choose k : ℕ) := by
  have blocks (v m : ℕ) : ((v+17*m).choose k : ZMod 17)=(v.choose k : ℕ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,period _ _ hk,ih]
  conv_lhs => rw [←Nat.mod_add_div n 17]
  exact blocks _ _

def place (r i : Fin 3) : Fin 9 := ⟨3*r.val+i.val, by omega⟩
def nodes : Fin 9 → Nat := ![0, 11, 13, 1, 8, 15, 3, 5, 16]
def weights : Fin 9 → Nat := ![30, 0, 36, 26, 29, 26, 36, 0, 30]
def coefficients : Fin 9 → Fin 13 → ℤ := ![![1, 16, 2, 13, 7, 6, 3, 1, 2, 11, 3, 2, 14], ![0, 0, 7, 13, 8, 15, 5, 9, 3, 2, 2, 13, 11], ![0, 0, 15, 6, 5, 4, 2, 1, 10, 10, 13, 15, 8], ![0, 0, 9, 8, 16, 5, 11, 13, 12, 9, 4, 5, 5], ![0, 0, 11, 1, 15, 9, 9, 12, 9, 4, 1, 8, 6], ![0, 0, 1, 14, 6, 7, 6, 8, 12, 7, 3, 14, 5], ![0, 0, 4, 5, 7, 11, 2, 16, 5, 1, 2, 12, 8], ![0, 0, 1, 14, 6, 7, 4, 5, 11, 3, 1, 5, 11], ![0, 0, 14, 9, 16, 13, 3, 16, 6, 1, 10, 7, 14]]
def left : Fin 10 → Fin 3 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 2]
def mid : Fin 10 → Fin 3 := ![0, 0, 0, 1, 1, 2, 1, 1, 2, 2]
def right : Fin 10 → Fin 3 := ![0, 1, 2, 1, 2, 2, 1, 2, 2, 2]
def mult : Fin 10 → Nat := ![1, 3, 3, 3, 6, 3, 1, 3, 3, 1]
abbrev Jet := Fin 13

def moment (d : Fin 9 → ℕ) (r : Fin 3) (t : Fin 10) :=
  d (place r (left t))+d (place r (mid t))+d (place r (right t))
def selected (i : Fin 9) (k : Jet) : ℤ := coefficients i k
def coeff (d : Fin 9 → ℕ) (i : Fin 9) (r : Fin 3) (t : Fin 10) : ℤ :=
  (mult t : ℤ) * ∑ k : Jet, selected i k * ((moment d r t).choose k.val : ℕ)
def delta (i : Fin 9) (r : Fin 3) (t : Fin 10) : ℤ :=
  if place r (left t)=i ∧ place r (mid t)=i ∧ place r (right t)=i then 1 else 0

theorem moment_mod (d : Fin 9 → ℕ) (hd : ∀ i,d i%17=nodes i) (r : Fin 3) (t : Fin 10) :
    moment d r t %17 = moment nodes r t %17 := by
  have a := hd (place r (left t))
  have b := hd (place r (mid t))
  have c := hd (place r (right t))
  unfold moment
  omega

def jetBits : Fin 17 → Jet → ZMod 17 := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 3, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 4, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 5, 10, 10, 5, 1, 0, 0, 0, 0, 0, 0, 0], ![1, 6, 15, 3, 15, 6, 1, 0, 0, 0, 0, 0, 0], ![1, 7, 4, 1, 1, 4, 7, 1, 0, 0, 0, 0, 0], ![1, 8, 11, 5, 2, 5, 11, 8, 1, 0, 0, 0, 0], ![1, 9, 2, 16, 7, 7, 16, 2, 9, 1, 0, 0, 0], ![1, 10, 11, 1, 6, 14, 6, 1, 11, 10, 1, 0, 0], ![1, 11, 4, 12, 7, 3, 3, 7, 12, 4, 11, 1, 0], ![1, 12, 15, 16, 2, 10, 6, 10, 2, 16, 15, 12, 1], ![1, 13, 10, 14, 1, 12, 16, 16, 12, 1, 14, 10, 13], ![1, 14, 6, 7, 15, 13, 11, 15, 11, 13, 15, 7, 6], ![1, 15, 3, 13, 5, 11, 7, 9, 9, 7, 11, 5, 13], ![1, 16, 1, 16, 1, 16, 1, 16, 1, 16, 1, 16, 1]]
theorem small (n : Fin 17) (k : Jet) : (n.val.choose k.val : ZMod 17)=jetBits n k := by
  revert n k
  decide +kernel
def rc (i : Fin 9) (r : Fin 3) (t : Fin 10) : ZMod 17 :=
  (mult t : ZMod 17) * ∑ k : Jet, (selected i k : ZMod 17) *
    jetBits ⟨moment nodes r t %17, Nat.mod_lt _ (by decide)⟩ k
theorem entryResidue (d : Fin 9 → ℕ) (hd : ∀ i,d i%17=nodes i) (i : Fin 9) (r : Fin 3) (t : Fin 10) :
    (coeff d i r t : ZMod 17)=rc i r t := by
  unfold coeff rc
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [residue _ _ (by have := k.isLt; omega),moment_mod d hd]
  exact small ⟨moment nodes r t % 17,Nat.mod_lt _ (by decide)⟩ k
theorem fixed : ∀ i r t, moment weights r t < 3*weights i ∨
    rc i r t = (delta i r t : ZMod 17) := by decide +kernel
theorem physicalEntries (d : Fin 9 → ℕ) (hd : ∀ i,d i%17=nodes i) (i : Fin 9) (r : Fin 3) (t : Fin 10) :
    moment weights r t < 3*weights i ∨ ((coeff d i r t-delta i r t : ℤ) : ZMod 17)=0 := by
  rcases fixed i r t with cheap|even
  · exact Or.inl cheap
  · right
    rw [Int.cast_sub,entryResidue d hd,even,sub_self]
end PEqualNP.Outside.L_gct_236.BenchmarkTable

namespace PEqualNP.Outside.L_gct_236.BenchmarkTable
open scoped BigOperators
open Polynomial
theorem binJet (e k : Nat) : ((1+X : ℝ[X])^e).coeff k = (e.choose k : Nat) := by
  induction e generalizing k with
  | zero =>
    calc
      _ = ((X:ℝ[X])^0).coeff k := by simp
      _ = _ := by rw [coeff_X_pow]; cases k <;> simp
  | succ e ih =>
    rw [pow_succ,mul_add,mul_one,coeff_add]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_mul_X,ih,ih,Nat.choose_succ_succ]
      push_cast
      ring

noncomputable def arm (c : Fin 3 → ℝ) (d : Fin 3 → Nat) : ℝ[X] :=
  ∑ i, C (c i)*X^(d i)
noncomputable def body (c : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → Fin 3 → Nat) : ℝ[X] :=
  ∑ r, (arm (c r) (d r))^3
theorem xvan (f : ℝ[X]) (h : X^13 ∣ f) (k : Fin 13) : f.coeff k.val=0 := by
  obtain ⟨p,rfl⟩ := h
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro pair hp
  have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have ne : pair.1≠13 := by have:=k.isLt;omega
  simp [coeff_X_pow,ne,Ne.symm ne]

theorem shifted {p : ℝ[X]} (h : 13 ≤ rootMultiplicity 1 p) :
    X^13 ∣ p.comp (1+X) := by
  obtain ⟨q,hq⟩ := (pow_dvd_pow (X-C (1:ℝ)) h).trans (pow_rootMultiplicity_dvd p 1)
  refine ⟨q.comp (1+X),?_⟩
  rw [hq,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  simp

noncomputable def prodTerm (c : Fin 3 → ℝ) (d : Fin 3 → Nat) (r : Nat) (i j l : Fin 3) : ℝ[X] :=
  C (c i*c j*c l)*(1+X)^(r+d i+d j+d l)

theorem expand (c : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → Fin 3 → Nat) :
    (body c d).comp (1+X)=∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
      prodTerm (c r) (d r) 0 i j l := by
  classical
  simp only [body,arm,sum_comp,mul_comp,pow_comp,X_comp,C_comp]
  apply Finset.sum_congr rfl
  intro r _
  rw [show (∑ i, C (c r i)*(1+X)^d r i)^3 =
      (∑ i, C (c r i)*(1+X)^d r i)*(∑ i, C (c r i)*(1+X)^d r i)*(∑ i, C (c r i)*(1+X)^d r i) by ring]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  simp [prodTerm,pow_add] <;> ring

theorem sumcoeff {I : Type*} (S : Finset I) (f : I → ℝ[X]) (k : Nat) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha,ih,coeff_add]

theorem integerRows (c : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → Fin 3 → Nat)
    (contact : 13 ≤ rootMultiplicity 1 (body c d)) (k : Fin 13) :
    (∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
      c r i*c r j*c r l*(((0+d r i+d r j+d r l).choose k.val : Nat) : ℝ))=0 := by
  have h := xvan _ (shifted contact) k
  rw [expand] at h
  simpa only [sumcoeff,prodTerm,coeff_C_mul,binJet] using h

theorem cubic (c : Fin 3 → ℝ) (e : Fin 3 → Nat) (f : Nat → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c i*c j*c k*f (e i+e j+e k)) =
    ∑ t : Fin 10, (mult t : ℝ) * f (e (left t)+e (mid t)+e (right t)) *
      (c (left t)*c (mid t)*c (right t)) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  norm_num [left,mid,right,mult,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  ring

def term (v : Fin 9 → ℝ) (r : Fin 3) (t : Fin 10) :=
  v (place r (left t))*v (place r (mid t))*v (place r (right t))
theorem moments (v : Fin 9 → ℝ) (d : Fin 9 → Nat)
    (h : 13 ≤ rootMultiplicity 1 (body (fun r j => v (place r j)) (fun r j => d (place r j)))) (k : Jet) :
    (∑ r : Fin 3, ∑ t : Fin 10, (mult t : ℝ) * ((moment d r t).choose k.val : Nat) * term v r t)=0 := by
  have h0 := integerRows _ _ h k
  simp only [zero_add] at h0
  calc
    _ = ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
      v (place r i)*v (place r j)*v (place r l)*((d (place r i)+d (place r j)+d (place r l)).choose k.val : Nat) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (cubic (fun j => v (place r j)) (fun j => d (place r j)) (fun n => (n.choose k.val : ℝ))).symm
    _ = 0 := h0

theorem liftRows (v : Fin 9 → ℝ) (d : Fin 9 → ℕ)
    (h : 13 ≤ rootMultiplicity 1 (body (fun r j => v (place r j)) (fun r j => d (place r j)))) (i : Fin 9) :
    (∑ r : Fin 3, ∑ t : Fin 10, (coeff d i r t : ℝ) * term v r t)=0 := by
  calc
    _ = ∑ r : Fin 3, ∑ t : Fin 10, ∑ k : Jet, (selected i k : ℝ) *
        ((mult t : ℝ) * ((moment d r t).choose k.val : Nat) * term v r t) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro t _
      simp [coeff,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ k : Jet, (selected i k : ℝ) *
      (∑ r : Fin 3, ∑ t : Fin 10, (mult t : ℝ)*((moment d r t).choose k.val : Nat)*term v r t) := by
      simp only [Finset.mul_sum]
      conv_lhs => enter [2,r]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = 0 := by simp [moments v d h]
end PEqualNP.Outside.L_gct_236.BenchmarkTable

namespace PEqualNP.Outside.L_gct_236.BenchmarkTable
open PEqualNP.Outside.L_gct_236.BenchmarkRank
open Polynomial
open scoped BigOperators

noncomputable def exponent (q : Fin 3 × Fin 10) : Mon 9 3 := by
  let a := singleExp (place q.1 (left q.2)) 1
  let b := singleExp (place q.1 (mid q.2)) 1
  let c := singleExp (place q.1 (right q.2)) 1
  exact ⟨fun j => (a.val j+b.val j)+c.val j, by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,a.property,b.property,c.property]⟩
theorem evalExponent (v : Fin 9 → ℝ) (q : Fin 3 × Fin 10) :
    monval v (exponent q).val=term v q.1 q.2 := by
  unfold exponent term
  simp only [monval_add,monval_single,pow_one]
theorem oneWeight (p : Fin 9 → ℕ) (j : Fin 9) (t : ℕ) :
    weight p (singleExp j t).val=t*p j := by
  classical
  simp [weight,singleExp,mul_ite,Nat.mul_comm]
theorem priceExponent (q : Fin 3 × Fin 10) :
    weight weights (exponent q).val=moment weights q.1 q.2 := by
  unfold exponent moment
  simp only [weight_add,oneWeight,one_mul]
theorem diagonal (i : Fin 9) (v : Fin 9 → ℝ) :
    (∑ r : Fin 3, ∑ t : Fin 10, (delta i r t : ℝ)*term v r t)=v i^3 := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ,delta,term,place,left,mid,right] <;> ring

theorem zeroAtOne (v : Fin 9 → ℝ) (d : Fin 9 → ℕ) (hd : ∀i, d i%17=nodes i)
    (h : 13 ≤ rootMultiplicity 1 (body (fun r j => v (place r j)) (fun r j => d (place r j)))) :
    ∀ i,v i=0 := by
  classical
  let w (i : Fin 9) (q : Fin 3 × Fin 10) : ℤ := coeff d i q.1 q.2 - delta i q.1 q.2
  have cheap (i : Fin 9) (q : Fin 3 × Fin 10) :
      weight weights (exponent q).val < weight weights (singleExp i 3).val ∨ (w i q : ZMod 17)=0 := by
    rw [priceExponent,oneWeight]
    exact physicalEntries d hd i q.1 q.2
  apply weightedTerms exponent w weights cheap v
  intro i
  simp only [Fintype.sum_prod_type,evalExponent,w,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,
    liftRows v d h i,diagonal i v]
  ring

set_option maxHeartbeats 1600000 in
theorem scale (v : Fin 9 → ℝ) (d : Fin 9 → ℕ) (x : ℝ) :
    (body (fun r j => v (place r j)) (fun r j => d (place r j))).comp (C x * X) =
    body (fun r j => v (place r j)*x^(d (place r j))) (fun r j => d (place r j)) := by
  classical
  unfold body
  rw [sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_comp]
  apply congrArg (fun p : ℝ[X] => p^3)
  unfold arm
  rw [sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,map_mul,map_pow]
  ring

theorem physicalTwelve (v : Fin 9 → ℝ) (d : Fin 9 → ℕ) (hd : ∀i,d i%17=nodes i)
    (x : ℝ) (hx : 0<x) (nonzero : body (fun r j => v (place r j)) (fun r j => d (place r j)) ≠ 0) :
    rootMultiplicity x (body (fun r j => v (place r j)) (fun r j => d (place r j))) ≤ 12 := by
  by_contra! bad
  let p := body (fun r j => v (place r j)) (fun r j => d (place r j))
  have scaled : (p.comp (C x * X)).rootMultiplicity 1 = p.rootMultiplicity x := by
    simpa using rootMultiplicity_comp_C_mul_X_add_C p x 0 1 (isUnit_iff_ne_zero.mpr hx.ne')
  have h : 13 ≤ (p.comp (C x*X)).rootMultiplicity 1 := by rw [scaled];exact bad
  unfold p at h
  rw [scale] at h
  have z := zeroAtOne (fun i => v i*x^(d i)) d hd h
  have wz (i : Fin 9) : v i=0 := (mul_eq_zero.mp (z i)).resolve_right (pow_ne_zero _ hx.ne')
  apply nonzero
  simp [body,arm,wz]
end PEqualNP.Outside.L_gct_236.BenchmarkTable
