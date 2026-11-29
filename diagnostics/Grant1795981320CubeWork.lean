import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669.CubeWork

theorem linear_vertices {E : Type} (T : Finset E) (m : Nat) (v : Int)
    (nz : v≠0) (bounded : v.natAbs≤m) (dim : T.card≤2+m.log2) :
    T.powerset.card≤4*m := by
  have pos : 0<v.natAbs := Int.natAbs_pos.mpr nz
  have hm : m≠0 := by omega
  rw [Finset.card_powerset]
  calc
    2^T.card ≤ 2^(2+m.log2) := Nat.pow_le_pow_right (by decide) dim
    _ = 4 * 2^m.log2 := by simp [pow_add]
    _ ≤ 4*m := Nat.mul_le_mul_left _ (Nat.log2_self_le hm)

theorem score_evaluations {E : Type} (T : Finset E) (m : Nat) (v : Int)
    (nz : v≠0) (bounded : v.natAbs≤m) (dim : T.card≤2+m.log2) :
    T.powerset.card*m ≤ 4*m*m :=
  Nat.mul_le_mul_right m (linear_vertices T m v nz bounded dim)

end PEqualNP.Outside.L_meta_33669.CubeWork
