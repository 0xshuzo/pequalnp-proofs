import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60338

section
variable {I : Type*} [DecidableEq I]

def select3 (a b c x : I) (i j k : Bool) : Bool :=
  if x=a then i else if x=b then j else if x=c then k else false

def localTest (a b c u v : I) (F : Bool → Bool → ℕ) (i j k : Bool) : ℕ :=
  F (select3 a b c u i j k) (select3 a b c v i j k)

lemma cubeBalance (a b c u v : I) (F : Bool → Bool → ℕ) :
    let h := localTest a b c u v F
    h false false false + h true true false + h true false true + h false true true =
      h true false false + h false true false + h false false true + h true true true := by
  dsimp only
  by_cases ua : u=a <;> by_cases ub : u=b <;> by_cases uc : u=c <;>
    by_cases va : v=a <;> by_cases vb : v=b <;> by_cases vc : v=c <;>
    simp only [localTest,select3,ua,ub,uc,va,vb,vc,if_true,if_false] <;> omega

end

section
variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open Finset
open scoped BigOperators

def rowFlip [DecidableEq I] (s : Finset I) (r : I → Bool) (x : I) : Bool :=
  xor (decide (x ∈ s)) (r x)

lemma oneDeleted (R : Ω → ℕ) (z : Ω) :
    (∑ i, if i=z then 0 else R i) + R z = ∑ i, R i := by
  classical
  have eq : (∑ i, if i=z then R i else 0) = R z := by simp
  rw [←eq, ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by by_cases h : i=z <;> simp [h])

lemma restoreFour (R Z U V : Ω → ℕ) (z : Ω) (f1 f2 f3 f4 : ℕ)
    (mom : R z+Z z+U z+V z=f1+f2+f3+f4) :
    (∑ i, if i=z then 0 else R i) + (∑ i, if i=z then 0 else Z i) +
    (∑ i, if i=z then 0 else U i) + (∑ i, if i=z then 0 else V i) +
    f1+f2+f3+f4 = (∑ i, R i)+(∑ i, Z i)+(∑ i, U i)+(∑ i, V i) := by
  have hR := oneDeleted R z
  have hZ := oneDeleted Z z
  have hU := oneDeleted U z
  have hV := oneDeleted V z
  omega
end
end PEqualNP.Outside.L_meta_60338
