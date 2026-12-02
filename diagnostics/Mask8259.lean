import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_8259.Masking
open PEqualNP.MetaComplexity.NestedCover

def readGate (join u h : Bool) := if join then u || h else u && h

/-- Exactly the semantic information supplied by a single binary read, with
all other input coordinates available to the suffix. -/
theorem factorizable {α : Type} (f : Bool → α → Bool) (H : α → Bool) (join : Bool) :
    (∃ D : Bool → α → Bool, ∀ u z, D (readGate join u (H z)) z = f u z) ↔
    ∀ z, f false z ≠ f true z → H z = !join := by
  constructor
  · rintro ⟨D, routes⟩ z different
    have lo := routes false z
    have hi := routes true z
    cases join <;> cases h : H z <;> simp_all [readGate]
  · intro active
    refine ⟨f,?_⟩
    intro u z
    by_cases diff : f false z = f true z
    · cases join <;> cases u <;> cases h : H z <;> simp_all [readGate]
    · have neutral := active z diff
      cases join <;> cases u <;> simp_all [readGate]

variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

/-- A transversal of the second neighbors masks increasing the raw input:
if all transversal vertices are active, then any newly created u-edge already
has an active edge at its other endpoint. -/
theorem transversal_mask (u : Fin n) (uoff : u ∉ A) (T : Finset (Fin n))
    (blocks : ∀ t, G.Adj u t → ∃ w ∈ T, G.Adj t w) (x : Fin n → Bool)
    (covered : ∀ w ∈ T, x w = true) :
    graphFun G A (Function.update x u true) = graphFun G A x := by
  apply Bool.eq_iff_iff.mpr
  simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (⟨i,ia,active⟩|⟨i,j,ij,ai,aj⟩)
    · have ne : i ≠ u := fun e => uoff (e ▸ ia)
      exact Or.inl ⟨i,ia,by simpa [Function.update_of_ne ne] using active⟩
    · by_cases hu : i = u
      · subst i
        have live : x j = true := by simpa [Function.update_of_ne ij.ne.symm] using aj
        obtain ⟨w,wt,jw⟩ := blocks j ij
        exact Or.inr ⟨j,w,jw,live,covered w wt⟩
      by_cases hju : j = u
      · subst j
        have live : x i = true := by simpa [Function.update_of_ne hu] using ai
        obtain ⟨w,wt,iw⟩ := blocks i ij.symm
        exact Or.inr ⟨i,w,iw,live,covered w wt⟩
      exact Or.inr ⟨i,j,ij,by simpa [Function.update_of_ne hu] using ai,
        by simpa [Function.update_of_ne hju] using aj⟩
  · have keep (i : Fin n) (h : x i = true) : Function.update x u true i = true := by
      by_cases e : i=u
      · subst i; simp
      · simpa [Function.update_of_ne e] using h
    rintro (⟨i,ia,ai⟩|⟨i,j,ij,ai,aj⟩)
    · exact Or.inl ⟨i,ia,keep i ai⟩
    · exact Or.inr ⟨i,j,ij,keep _ ai,keep _ aj⟩

/-- Feed the OR of u and a computed conjunction into all original u ports.
This preserves the full graph function, including on negative boards. -/
theorem legal_or_helper (u : Fin n) (uoff : u ∉ A) (T : Finset (Fin n))
    (blocks : ∀ t, G.Adj u t → ∃ w ∈ T, G.Adj t w) (x : Fin n → Bool) :
    graphFun G A (Function.update x u (x u || decide (∀ w ∈ T, x w = true))) =
      graphFun G A x := by
  classical
  by_cases h : ∀ w ∈ T, x w = true

  · have yes : decide (∀ w ∈ T, x w = true) = true := decide_eq_true h
    rw [yes,Bool.or_true]
    exact transversal_mask G A u uoff T blocks x h
  · have no : decide (∀ w ∈ T, x w = true) = false := decide_eq_false h
    rw [no,Bool.or_false]
    simp

end PEqualNP.Outside.L_meta_8259.Masking
