import Mathlib

namespace MatchingRectangleFloor.PhysicalPairing
open Finset
variable {R D P : Type} [DecidableEq R]
abbrev V (R D P : Type) := R ⊕ (D ⊕ P)

/-- Pair the fixed points of the real involution to the dummies, and keep
all padding points fixed. The choice of g can depend on the real matching alone. -/
def hop (f : Equiv.Perm R) (g : {z // f z = z} ≃ D) : V R D P → V R D P
  | .inl r => if h : f r = r then .inr (.inl (g ⟨r,h⟩)) else .inl (f r)
  | .inr (.inl d) => .inl (g.symm d).val
  | .inr (.inr p) => .inr (.inr p)

theorem twice (f : Equiv.Perm R) (hinv : ∀ r, f (f r) = r)
    (g : {z // f z = z} ≃ D) (z : V R D P) : hop f g (hop f g z) = z := by
  rcases z with r | d
  · by_cases eq : f r = r
    · simp [hop,eq]
    · have h : f (f r) ≠ f r := fun t => eq (f.injective t)
      simp [hop,eq,h,hinv]
  · rcases d with d|p
    · simp [hop,(g.symm d).property]
    · rfl

def permutation (f : Equiv.Perm R) (hinv : ∀ r, f (f r) = r)
    (g : {z // f z = z} ≃ D) : Equiv.Perm (V R D P) :=
  { toFun := hop f g, invFun := hop f g, left_inv := twice f hinv g, right_inv := twice f hinv g }

/-- The actual two sets queried on the two shores. U is the real pool left
after removing the retained markers. -/
def left [Fintype P] (U : Finset R) (w : R) : Finset (V R D P) :=
  (U.erase w).disjSum ((∅ : Finset D).disjSum (univ : Finset P))
def right (U : Finset R) : Finset (V R D P) := U.disjSum (∅ : Finset (D ⊕ P))

theorem exact_shores [Fintype P] (U : Finset R) (w : R) (hw : w∈U)
    (k : ℕ) (u : U.card = 2*k+1) :
    (left (D:=D) (P:=P) U w).card + (right (D:=D) (P:=P) U).card =
      4*k+Fintype.card P+1 := by
  simp [left,right,Finset.card_erase_of_mem hw,u]
  <;> omega

/-- Every valid returned index and its mate are real uncovered points of a
nontrivial real edge. Dummy edges and padding fixed points cannot be returned. -/
theorem valid_edge [Fintype P] (f : Equiv.Perm R) (g : {z // f z = z} ≃ D)
    (U : Finset R) (w : R) (z : V R D P)
    (hz : z∈left U w) (hy : hop f g z∈right U) :
    ∃ r : R, z = Sum.inl r ∧ f r ≠ r ∧ r∈U ∧ f r∈U := by
  rcases z with r|d
  · have l : r∈U.erase w := by simpa [left] using hz
    by_cases h : f r = r
    · simp [hop,h,right] at hy
    · have y : f r∈U := by simpa [hop,h,right] using hy
      exact ⟨r,rfl,h,(mem_erase.mp l).2,y⟩
  · rcases d with d|p
    · simp [left] at hz
    · simp [hop,right] at hy

end MatchingRectangleFloor.PhysicalPairing
