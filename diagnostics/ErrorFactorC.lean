import Mathlib

namespace RankDefect
open LinearMap Module
variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]

def swapKer (u : B →ₗ[K] A) (v : A →ₗ[K] B) :
    ker (LinearMap.id - u.comp v) ≃ₗ[K] ker (LinearMap.id - v.comp u) where
  toFun x := ⟨v x, by
    have hx : (x : A) - u (v x) = 0 := x.property
    change v x - v (u (v x)) = 0
    rw [← sub_eq_zero.mp hx, sub_self]⟩
  invFun y := ⟨u y, by
    have hy : (y : B) - v (u y) = 0 := y.property
    change u y - u (v (u y)) = 0
    rw [← sub_eq_zero.mp hy, sub_self]⟩
  left_inv x := by
    apply Subtype.ext
    have hx : (x : A) - u (v x) = 0 := x.property
    exact (sub_eq_zero.mp hx).symm
  right_inv y := by
    apply Subtype.ext
    have hy : (y : B) - v (u y) = 0 := y.property
    exact (sub_eq_zero.mp hy).symm
  map_add' x y := Subtype.ext (v.map_add (x : A) (y : A))
  map_smul' c x := Subtype.ext (v.map_smul c (x : A))

theorem defectPrice [FiniteDimensional K A] [FiniteDimensional K B]
    (u : B →ₗ[K] A) (v : A →ₗ[K] B) (k : ℕ)
    (h : finrank K (range (LinearMap.id - u.comp v)) ≤ k) :
    finrank K A + finrank K (range (LinearMap.id - v.comp u)) ≤ k + finrank K B := by
  have hr := (swapKer u v).finrank_eq
  have ha := (LinearMap.id - u.comp v).finrank_range_add_finrank_ker
  have hb := (LinearMap.id - v.comp u).finrank_range_add_finrank_ker
  omega

end RankDefect

namespace PEqualNP.Outside.L_meta_10008.Rigidity
open Finset
open scoped BigOperators
abbrev V := Fin 31
abbrev F := ZMod 2
def rows : Array ℕ := #[1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def N : Matrix V V F := fun p l => if (rows[p.val]!).testBit l.val then 0 else 1
def L {k : ℕ} (R : Fin k → Finset V × Finset V) : Matrix V (Fin k) F :=
  fun p t => if p ∈ (R t).1 then 1 else 0
def H {k : ℕ} (R : Fin k → Finset V × Finset V) : Matrix (Fin k) V F :=
  fun t l => if l ∈ (R t).2 then 1 else 0
def parityError {k : ℕ} (R : Fin k → Finset V × Finset V) : Matrix V V F :=
  N - L R * H R

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem orthogonal : N * N.transpose = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel

private theorem subLin {a b : Type*} [Fintype b] (X Y : Matrix a b F) :
    (X-Y).mulVecLin = X.mulVecLin - Y.mulVecLin := by
  apply LinearMap.ext
  intro x
  change (X-Y).mulVec x = X.mulVec x - Y.mulVec x
  exact Matrix.sub_mulVec X Y x

abbrev Errors {k : ℕ} (R : Fin k → Finset V × Finset V) :=
  { f : V × V // parityError R f.1 f.2 ≠ 0 }

private theorem binary_one (x : F) (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | rfl | exact (h rfl).elim

def wires {k : ℕ} (R : Fin k → Finset V × Finset V) : Matrix (Errors R) (Errors R) F :=
  Matrix.of (fun i j => N j.val.1 i.val.2)

theorem factorSupport {k : ℕ} (R : Fin k → Finset V × Finset V) :
    ∃ (P : Matrix V (Errors R) F) (Q : Matrix (Errors R) V F),
      P*Q = parityError R ∧ (Q*N.transpose)*P = wires R := by
  classical
  let P : Matrix V (Errors R) F := fun p z => if p = z.val.1 then 1 else 0
  let Q : Matrix (Errors R) V F := fun z l => if z.val.2 = l then 1 else 0
  have account : P * Q = parityError R := by
    ext p l
    rw [Matrix.mul_apply]
    by_cases hz : parityError R p l = 0
    · rw [hz]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hp : p = z.val.1
      · have hl : z.val.2 ≠ l := by
          intro he
          apply z.property
          simpa only [← hp, he] using hz
        simp [Q,hl]
      · simp [P,hp]
    · let zz : Errors R := ⟨(p,l),hz⟩
      rw [Finset.sum_eq_single zz]
      · simp [P,Q,zz,binary_one _ hz]
      · intro z _ hne
        by_cases hp : p = z.val.1
        · have hl : z.val.2 ≠ l := by
            intro he
            exact hne (Subtype.ext (Prod.ext hp.symm he))
          simp [Q,hl]
        · simp [P,hp]
      · simp
  have single : ∀ (i : Errors R) (j : V), (Q*N.transpose) i j = N j i.val.2 := by
    intro i j
    rw [Matrix.mul_apply]
    simp [Q, ite_mul, Matrix.transpose_apply]
  have gram : (Q*N.transpose)*P = wires R := by
    ext i j
    rw [Matrix.mul_apply]
    simp [single,P,mul_ite,wires]
  exact ⟨P,Q,account,gram⟩

end PEqualNP.Outside.L_meta_10008.Rigidity
