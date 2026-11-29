import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.CrossingBit
variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- A crossing private edge forces its inside singleton to give the other
value of the shared bit. The decoder's external singleton alone is false. -/
theorem different (h : Finset I → Bool) (f : Bool → Finset J → Bool)
    (i : I) (j : J) (emptyIn : f (h ∅) {j} = false)
    (crossEdge : f (h {i}) {j} = true) : h {i} ≠ h ∅ := by
  intro eq
  rw [eq, emptyIn] at crossEdge
  cases crossEdge

/-- If some missing edge crosses the interface, there cannot also be a
missing edge wholly inside it. The outside is empty in the latter test. -/
theorem noInternal (h : Finset I → Bool) (f : Bool → Finset J → Bool)
    (i a b : I) (j : J) (base : f (h ∅) ∅ = false)
    (one : f (h {i}) ∅ = false) (emptyIn : f (h ∅) {j} = false)
    (crossEdge : f (h {i}) {j} = true) : f (h {a,b}) ∅ = false := by
  have distinct := different h f i j emptyIn crossEdge
  cases z : h ∅ <;> cases t : h {i} <;> cases q : h {a,b} <;> simp_all

/-- Two crossing private edges force the crossed dyads at the same one-bit
interface. The function inside the cut and its decoder are both arbitrary. -/
theorem crossed (h : Finset I → Bool) (f : Bool → Finset J → Bool)
    (i k : I) (j l : J) (sj : f (h ∅) {j} = false)
    (sl : f (h ∅) {l} = false) (ij : f (h {i}) {j} = true)
    (kl : f (h {k}) {l} = true) : f (h {i}) {l} = true ∧ f (h {k}) {j} = true := by
  have first := different h f i j sj ij
  have second := different h f k l sl kl
  have eq : h {i} = h {k} := by
    cases z : h ∅ <;> cases a : h {i} <;> cases b : h {k} <;> simp_all
  exact ⟨eq.symm ▸ kl, eq ▸ ij⟩
end PEqualNP.Outside.L_meta_9838.CrossingBit
