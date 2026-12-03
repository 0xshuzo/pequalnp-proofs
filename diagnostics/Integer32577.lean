import PEqualNP.Defs
namespace PEqualNP.Outside.Integer32577
open scoped BigOperators

theorem quotient (u v : Nat) (hv : 0<v) :
    ⌊(u:ℝ)/(v:ℝ)⌋₊ = u/v := by
  have pos : (0:ℝ)<v := by exact_mod_cast hv
  have L := Nat.div_mul_le_self u v
  have U := Nat.mod_lt u hv
  have E := Nat.div_add_mod u v
  have U' : u < (u/v+1)*v := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (u/v) v]; omega
  apply Nat.le_antisymm
  · apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt (by positivity)).2
    exact (div_lt_iff₀ pos).2 (by exact_mod_cast U')
  · apply Nat.le_floor
    exact (le_div_iff₀ pos).2 (by exact_mod_cast L)

def denominator (r : Nat) (hits : List Nat) := (hits.map (fun k => max r (4*k))).prod
def report (b factor r : Nat) (hits : List Nat) :=
  (4*b*factor*(4*r)^hits.length) / denominator r hits

theorem dpos {r : Nat} (hr : 0<r) (hits : List Nat) : 0<denominator r hits := by
  induction hits with
  | nil => simp [denominator]
  | cons k xs ih =>
    change 0<max r (4*k)*denominator r xs
    exact Nat.mul_pos (lt_of_lt_of_le hr (le_max_left _ _)) ih

theorem reciprocals (r : Nat) (hr : 0<r) (xs : List Nat) :
    (xs.map (fun k => (4*(r:ℝ))/(max r (4*k):Nat))).prod =
      (4*(r:ℝ))^xs.length/(denominator r xs:ℝ) := by
  induction xs with
  | nil => simp [denominator]
  | cons k xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,ih]
    change _ = _ / ((max r (4*k) * denominator r xs:Nat):ℝ)
    push_cast
    ring

theorem realReport (b F r : Nat) (hr : 0<r) (xs : List Nat) :
    report b F r xs = ⌊4*(b:ℝ)*F *
      (xs.map (fun k => (4*(r:ℝ))/(max r (4*k):Nat))).prod⌋₊ := by
  unfold report
  rw [←quotient _ _ (dpos hr xs),reciprocals r hr]
  congr 1
  push_cast
  ring

theorem ratioClip (r k : Nat) (hr : 0<r) :
    (4*(r:ℝ))/(max r (4*k):Nat) = 1/max (1/4:ℝ) ((k:ℝ)/r) := by
  have pos : (0:ℝ)<r := by exact_mod_cast hr
  by_cases h : 4*k≤r
  · rw [max_eq_left h,max_eq_left]
    · field_simp
    · apply (div_le_iff₀ pos).2
      have h' : (4:ℝ)*k≤r := by exact_mod_cast h
      linarith
  · have le := Nat.le_of_not_ge h
    rw [max_eq_right le,max_eq_right]
    · push_cast; field_simp; ring
    · apply (le_div_iff₀ pos).2
      have h' : (r:ℝ)≤4*k := by exact_mod_cast le
      linarith

end PEqualNP.Outside.Integer32577
