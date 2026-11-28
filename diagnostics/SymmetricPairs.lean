import PEqualNP.Defs

namespace SymmetricPairs
open scoped BigOperators
abbrev Vec (k : Nat) := Fin k → ZMod 2
def dot {k : Nat} (x y : Vec k) : ZMod 2 := ∑ i, x i*y i
def unit {k : Nat} (i : Fin k) : Vec k := fun j => if j=i then 1 else 0
theorem coord {k : Nat} (x : Vec k) (i : Fin k) : dot (unit i) x = x i := by
  classical
  simp [dot,unit,ite_mul]
theorem add_left {k : Nat} (a b c : Vec k) : dot (a+b) c = dot a c + dot b c := by
  simp [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]
theorem add_right {k : Nat} (a b c : Vec k) : dot a (b+c) = dot a b + dot a c := by
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
def consumed {k : Nat} (u v : Vec k) : Finset (Vec k) := {u,v}

theorem swap {k : Nat} (P : Vec k → Vec k) (decoder : Finset (Vec k) → ZMod 2)
    (matchCells : ∀ p q, decoder (consumed p q) = dot p (P q)) :
    ∀ u v, dot u (P v) = dot v (P u) := by
  intro u v
  rw [← matchCells u v,← matchCells v u]
  congr 1
  exact Finset.pair_comm _ _

theorem row_formula {k : Nat} (P : Vec k → Vec k) (symm : ∀ u v, dot u (P v) = dot v (P u)) :
    ∀ x i, P x i = ∑ j, x j * (P (unit i)) j := by
  intro x i
  rw [← coord (P x) i,symm]
  rfl
theorem linearizes {k : Nat} (P : Vec k → Vec k) (symm : ∀ u v, dot u (P v) = dot v (P u))
    (u v : Vec k) : P (u+v) = P u + P v := by
  funext i
  change P (u+v) i = P u i + P v i
  rw [row_formula P symm (u+v) i,row_formula P symm u i,row_formula P symm v i]
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
theorem diagonal_character {k : Nat} (P : Vec k → Vec k)
    (symm : ∀ u v, dot u (P v) = dot v (P u)) (u v : Vec k) :
    dot (u+v) (P (u+v)) = dot u (P u) + dot v (P v) := by
  rw [linearizes P symm,add_left,add_right,add_right,symm v u]
  have h : (2 : ZMod 2) = 0 := by decide
  calc
    _ = dot u (P u) + dot v (P v) + 2*dot u (P v) := by ring
    _ = _ := by rw [h,zero_mul,add_zero]
end SymmetricPairs
