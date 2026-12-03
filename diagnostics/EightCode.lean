import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_238_Eight
open scoped BigOperators
abbrev F := ZMod 3

def jet (r : Fin 3) (t : Fin 8) (d : Fin 9) : F :=
  ((3*d.val+r.val).choose (3*t.val) : Nat)
def weights : Array F := #[1,2,1,2,1,2,1,2,0,1,1,0,2,2,0,1,0,0,1,0,0,2,0,0,0,0,0,1,2,1,1,2,0,0,0,0,1,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]
def w (i : Fin 9) (t : Fin 8) : F := weights[8*i.val+t.val]?.getD 0

set_option maxRecDepth 4096
theorem verified : ∀ (r : Fin 3) (j i : Fin 9), ∑ t : Fin 8, w j t * jet r t i =
    (if i=j then 1 else 0) - (if i=8 then 1 else 0) := by decide +kernel

/-- The eighth residue jet makes the remaining nine coordinates constant. -/
theorem constant (r : Fin 3) (x : Fin 9 → F)
    (rows : ∀ t : Fin 8, ∑ i : Fin 9, jet r t i*x i=0) : ∀ j, x j=x 8 := by
  intro j
  have z : (∑ i : Fin 9, ((if i=j then 1 else 0)-(if i=8 then 1 else 0) : F)*x i) = 0 := by
    calc
      _ = ∑ i : Fin 9, (∑ t : Fin 8, w j t*jet r t i)*x i := by simp only [verified]
      _ = ∑ t : Fin 8, ∑ i : Fin 9, (w j t*jet r t i)*x i := by
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = ∑ t : Fin 8, w j t*(∑ i : Fin 9, jet r t i*x i) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = 0 := by simp [rows]
  simpa [sub_mul,Finset.sum_sub_distrib,ite_mul] using z

theorem missing (r : Fin 3) (x : Fin 9 → F)
    (rows : ∀ t : Fin 8, ∑ i : Fin 9, jet r t i*x i=0)
    (emptySlot : ∃ j, x j=0) : ∀ i, x i=0 := by
  obtain ⟨j,hj⟩ := emptySlot
  intro i
  exact (constant r x rows i).trans ((constant r x rows j).symm.trans hj)

theorem oneRemaining (x : Fin 3 → Fin 9 → F) (r : Fin 3)
    (rows : ∀ k : Fin 22, ∑ z : Fin 3 × Fin 9,
      (((3*z.2.val+z.1.val).choose k.val : Nat) : F)*x z.1 z.2=0)
    (others : ∀ a, a ≠ r → ∀ d, x a d=0) (emptySlot : ∃ d,x r d=0) :
    ∀ a d, x a d=0 := by
  intro a
  by_cases e : a=r
  · subst a
    apply missing r (x r) _ emptySlot
    intro t
    have h := rows ⟨3*t.val, by have := t.isLt; omega⟩
    rw [Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single r] at h
    · exact h
    · intro b _ br
      simp [others b br]
    · simp
  · exact others a e

end PEqualNP.Outside.L_gct_238_Eight
