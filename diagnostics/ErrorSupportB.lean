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

set_option maxHeartbeats 1600000 in
theorem rankGate {k : ℕ} {I : Type} [Fintype I] [DecidableEq I] (R : Fin k → Finset V × Finset V)
    (P : Matrix V I F) (Q : Matrix I V F)
    (account : P * Q = parityError R) :
    31 + (1 - (Q * N.transpose) * P).rank ≤ k + Fintype.card I := by
  let T := Q * N.transpose
  have eq : (1 : Matrix V V F) - P * T = (L R * H R) * N.transpose := by
    have cancel : N - parityError R = L R * H R := by
      unfold parityError
      abel
    calc (1 : Matrix V V F) - P * T = (N - P * Q) * N.transpose := by
           simp only [sub_mul, orthogonal, Matrix.mul_assoc, T]
         _ = (L R * H R) * N.transpose := by rw [account,cancel]
  have left : (1 - P * T).rank ≤ k := by
    rw [eq]
    calc ((L R * H R) * N.transpose).rank ≤ (L R * H R).rank := Matrix.rank_mul_le_left _ _
         _ ≤ (L R).rank := Matrix.rank_mul_le_left _ _
         _ = Module.finrank F (LinearMap.range (L R).mulVecLin) := rfl
         _ ≤ Module.finrank F (Fin k → F) := LinearMap.finrank_range_le _
         _ = Fintype.card (Fin k) := Module.finrank_pi F
         _ = k := Fintype.card_fin k
  have h1 : (1 - P * T).mulVecLin = LinearMap.id - P.mulVecLin.comp T.mulVecLin := by
    rw [subLin, Matrix.mulVecLin_one, Matrix.mulVecLin_mul]
  have h2 : (1 - T * P).mulVecLin = LinearMap.id - T.mulVecLin.comp P.mulVecLin := by
    rw [subLin, Matrix.mulVecLin_one, Matrix.mulVecLin_mul]
  change Module.finrank F (LinearMap.range (1 - P * T).mulVecLin) ≤ k at left
  rw [h1] at left
  have h := RankDefect.defectPrice P.mulVecLin T.mulVecLin k left
  rw [← h2] at h
  change 31 + Module.finrank F (LinearMap.range (1 - T * P).mulVecLin) ≤ _
  simpa only [Module.finrank_pi, Fintype.card_fin] using h



abbrev Errors {k : ℕ} (R : Fin k → Finset V × Finset V) :=
  { f : V × V // parityError R f.1 f.2 ≠ 0 }

private theorem binary_one (x : F) (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | rfl | exact (h rfl).elim

set_option maxHeartbeats 1600000 in
theorem exactPrice {k : ℕ} (R : Fin k → Finset V × Finset V) :
    31 + ((1 : Matrix (Errors R) (Errors R) F) -
      ((fun (i j : Errors R) => N j.val.1 i.val.2) : Matrix (Errors R) (Errors R) F)).rank ≤ k + Fintype.card (Errors R) := by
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
  have gram : (Q*N.transpose)*P = (fun (i j : Errors R) => N j.val.1 i.val.2) := by
    ext i j
    rw [Matrix.mul_apply]
    simp [single,P,mul_ite]
  have h := rankGate R P Q account
  simpa only [gram] using h

end PEqualNP.Outside.L_meta_10008.Rigidity
