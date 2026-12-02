import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.ClusterTail
open Finset
abbrev K := ZMod 23
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
def beta (i j : Fin 5) : K := (2 : K) / (((11+i.val+j.val : Nat) : K) * ((12+i.val+j.val : Nat) : K))
def certificate : Array (Array Nat) := #[#[4, 8, 17, 12, 19], #[8, 13, 16, 10, 17], #[17, 16, 12, 11, 7], #[12, 10, 11, 20, 13], #[19, 17, 7, 13, 19]]
def back (i j : Fin 5) : K := ((certificate[i.val]!)[j.val]! : Nat)
theorem entry : ∀ i j : Fin 5,
    (∑ k : Fin 5, back i k * beta k j) = if i=j then 1 else 0 := by decide +kernel
theorem independent (x : Fin 5→K) (h : ∀ i : Fin 5, (∑ j : Fin 5, beta i j*x j)=0) (i : Fin 5) : x i=0 := by
  have sm : (∑ k : Fin 5, back i k * ∑ j : Fin 5, beta k j*x j)=0 := by simp [h]
  simp_rw [Finset.mul_sum] at sm
  rw [Finset.sum_comm] at sm
  simp_rw [←mul_assoc,←Finset.sum_mul,entry] at sm
  simpa using sm
/-- The order-four annihilator of four arbitrary exponential nodes. -/
theorem four_annihilator {F : Type*} [CommRing F] (a b c d : F) (e : Fin 4 → F)
    (support : ∀ i,e i=a ∨ e i=b ∨ e i=c ∨ e i=d) (w : Fin 4→F) (n : Nat) :
    let m := fun k : Nat => ∑ i : Fin 4, w i * e i^(n+k)
    m 4 - (a+b+c+d)*m 3 + (a*b+a*c+a*d+b*c+b*d+c*d)*m 2
      - (a*b*c+a*b*d+a*c*d+b*c*d)*m 1 + (a*b*c*d)*m 0 = 0 := by
  dsimp only
  simp_rw [pow_add]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rcases support i with h|h|h|h <;> rw [h] <;> ring
end PEqualNP.Outside.L_gct_238.ClusterTail
