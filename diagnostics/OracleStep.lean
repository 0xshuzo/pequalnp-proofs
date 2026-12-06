import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_171444_aux.OracleStep
open Finset
variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq J]

def matrix (base : V→V→ℝ) (free : V→V→Bool) (slot : V→V→J) (y : J→ℝ) (i k : V) :=
  base i k + if free i k then y (slot i k) else 0

def test (M : V→V→ℝ) (w : V→ℝ) := ∑i,∑k,w i*w k*M i k

def normal (free : V→V→Bool) (slot : V→V→J) (w : V→ℝ) (j : J) :=
  ∑i,∑k,if free i k=true ∧ slot i k=j then w i*w k else 0

theorem cut_identity (base : V→V→ℝ) (free : V→V→Bool) (slot : V→V→J) (w : V→ℝ) (y z : J→ℝ) :
    (∑j,normal free slot w j * (z j-y j)) =
      test (matrix base free slot z) w - test (matrix base free slot y) w := by
  classical
  simp only [normal,Finset.sum_mul,test,←Finset.sum_sub_distrib]
  conv_lhs => rw [Finset.sum_comm];enter [2,i];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  cases h : free i k <;> simp [h,matrix,ite_mul] <;> ring

theorem separating (base : V→V→ℝ) (free : V→V→Bool) (slot : V→V→J) (w : V→ℝ) (y z : J→ℝ)
    (bad : test (matrix base free slot y) w≤0) (strict : 0<test (matrix base free slot z) w) :
    0<∑j,normal free slot w j * (z j-y j) := by
  rw [cut_identity]
  linarith

theorem half_ellipsoid {m t z : ℝ} (dim : 2≤m) (lo : 0≤t) (hi : t≤1) (ball : t^2+z≤1) :
    ((m+1)*t-1)^2 + (m^2-1)*z≤m^2 := by
  have a : 0≤m^2-1 := by nlinarith
  have h:=mul_le_mul_of_nonneg_left (show z≤1-t^2 by linarith) a
  have b:=mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (show 0≤2*(m+1) by linarith) lo) (show t-1≤0 by linarith)
  nlinarith only [h,b]

theorem volume_loss {m : ℝ} (dim : 3≤m) :
    (m/2)*Real.log (m^2/(m^2-1))+(1/2)*Real.log ((m-1)/(m+1)) ≤ -(1/(8*m)) := by
  have pm : 0<m := by linarith
  have a : 0<m^2-1 := by nlinarith
  have b : 0<m-1 := by linarith
  have h:=Real.log_le_sub_one_of_pos (show 0<m^2/(m^2-1) by positivity)
  have j:=Real.log_le_sub_one_of_pos (show 0<(m-1)/(m+1) by positivity)
  calc _ ≤ (m/2)*(m^2/(m^2-1)-1)+(1/2)*((m-1)/(m+1)-1) := by gcongr
       _ = (2-m)/(2*(m^2-1)) := by field_simp; ring
       _ ≤ _ := by
        rw [show -(1/(8*m))= (-1)/(8*m) by ring]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_nonneg (show 0≤m-3 by linarith) pm]

end PEqualNP.Outside.L_meta_171444_aux.OracleStep
