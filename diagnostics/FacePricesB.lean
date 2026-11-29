import PEqualNP.Outside.L_meta_17265
namespace FacePrice9743
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.Outside.L_meta_17265_aux
open GraphPacking3241 MatrixPacking3241
def frame0 : GraphPacking3241.Matrix 4 4 := {(0, 0),(1, 1),(2, 0),(2, 1),(2, 2),(3, 2),(3, 3)}
theorem four0 : FourFree frame0 := by unfold FourFree; decide +kernel
theorem purchases0 : ∀ (p : Finset (Fin 4)) (q : Finset (Fin 4)), (∀ e ∈ frame0, e.1 ∈ p ∨ e.2 ∈ q) → 4 ≤ p.card+q.card := by decide +kernel
theorem folded0 (C : Circuit) (ao : IsAO2 (4+4) C)
    (exactFrame : ∀ x, circuitFun (4+4) C x =
      decide (∃ e ∈ frame0, x (Fin.castAdd 4 e.1) = true ∧ x (Fin.natAdd 4 e.2) = true)) :
    10 ≤ C.size := by
  obtain ⟨p,q,demand,price⟩ := officialBudget NormalizeCores3241.census frame0 four0 (by decide) C ao exactFrame
  have lower := purchases0 p q demand
  have area : frame0.card = 7 := by decide
  omega
def frame1 : GraphPacking3241.Matrix 3 3 := {(0, 0),(1, 0),(1, 1),(2, 1),(2, 2)}
theorem four1 : FourFree frame1 := by unfold FourFree; decide +kernel
theorem purchases1 : ∀ (p : Finset (Fin 3)) (q : Finset (Fin 3)), (∀ e ∈ frame1, e.1 ∈ p ∨ e.2 ∈ q) → 3 ≤ p.card+q.card := by decide +kernel
theorem folded1 (C : Circuit) (ao : IsAO2 (3+3) C)
    (exactFrame : ∀ x, circuitFun (3+3) C x =
      decide (∃ e ∈ frame1, x (Fin.castAdd 3 e.1) = true ∧ x (Fin.natAdd 3 e.2) = true)) :
    7 ≤ C.size := by
  obtain ⟨p,q,demand,price⟩ := officialBudget NormalizeCores3241.census frame1 four1 (by decide) C ao exactFrame
  have lower := purchases1 p q demand
  have area : frame1.card = 5 := by decide
  omega
def frame2 : GraphPacking3241.Matrix 3 3 := {(0, 0),(1, 1),(2, 0),(2, 1),(2, 2)}
theorem four2 : FourFree frame2 := by unfold FourFree; decide +kernel
theorem purchases2 : ∀ (p : Finset (Fin 3)) (q : Finset (Fin 3)), (∀ e ∈ frame2, e.1 ∈ p ∨ e.2 ∈ q) → 3 ≤ p.card+q.card := by decide +kernel
theorem folded2 (C : Circuit) (ao : IsAO2 (3+3) C)
    (exactFrame : ∀ x, circuitFun (3+3) C x =
      decide (∃ e ∈ frame2, x (Fin.castAdd 3 e.1) = true ∧ x (Fin.natAdd 3 e.2) = true)) :
    7 ≤ C.size := by
  obtain ⟨p,q,demand,price⟩ := officialBudget NormalizeCores3241.census frame2 four2 (by decide) C ao exactFrame
  have lower := purchases2 p q demand
  have area : frame2.card = 5 := by decide
  omega
def frame3 : GraphPacking3241.Matrix 4 4 := {(0, 0),(1, 1),(2, 0),(2, 2),(3, 1),(3, 3)}
theorem four3 : FourFree frame3 := by unfold FourFree; decide +kernel
theorem purchases3 : ∀ (p : Finset (Fin 4)) (q : Finset (Fin 4)), (∀ e ∈ frame3, e.1 ∈ p ∨ e.2 ∈ q) → 4 ≤ p.card+q.card := by decide +kernel
theorem folded3 (C : Circuit) (ao : IsAO2 (4+4) C)
    (exactFrame : ∀ x, circuitFun (4+4) C x =
      decide (∃ e ∈ frame3, x (Fin.castAdd 4 e.1) = true ∧ x (Fin.natAdd 4 e.2) = true)) :
    9 ≤ C.size := by
  obtain ⟨p,q,demand,price⟩ := officialBudget NormalizeCores3241.census frame3 four3 (by decide) C ao exactFrame
  have lower := purchases3 p q demand
  have area : frame3.card = 6 := by decide
  omega
end FacePrice9743
