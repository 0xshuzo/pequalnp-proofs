import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238_Group
open scoped BigOperators
def left (t : Fin 16) : Fin 4 := match t.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | _ => 2
def middle (t : Fin 16) : Fin 4 := match t.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 3
  | 9 => 1
  | 10 => 1
  | 11 => 2
  | 12 => 2
  | 13 => 3
  | 14 => 2
  | _ => 3
def right (t : Fin 16) : Fin 4 := match t.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | 9 => 2
  | 10 => 3
  | 11 => 2
  | 12 => 3
  | 13 => 3
  | 14 => 3
  | _ => 3
def weight (t : Fin 16) : Nat := match t.val with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 1
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 2
  | 13 => 1
  | 14 => 1
  | _ => 1
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
theorem cubic (c : Fin 4 → ℝ) (d : Fin 4 → Nat) (f : Nat → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, c i*c j*c k*f (d i+d j+d k)) =
    (∑ i, f (3*d i)*(c i)^3) + 3 * (∑ t : Fin 16,
      (weight t : ℝ) * f (d (left t) + d (middle t) + d (right t))*
      (c (left t)*c (middle t)*c (right t))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  norm_num [left,middle,right,weight,three_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  ring

end PEqualNP.Outside.L_gct_238_Group
