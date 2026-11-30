import PEqualNP.Defs
namespace Projection857
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rowCircuit : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [18, 14]⟩, ⟨.or, [4, 17]⟩], 20⟩
theorem rowBound : Monotone2 rowCircuit ∧ rowCircuit.size = 13 ∧
    ∀ u v : Fin 4, u.val < 3 →
       rowCircuit.eval (PEqualNP.Represents.oneEach u v) = (857 : ℕ).testBit (4*u.val+v.val) ∧
       ({rowCircuit with output := 19} : Circuit).eval (PEqualNP.Represents.oneEach u v) = !((857 : ℕ).testBit (4*u.val+v.val)) := by
  refine ⟨?_, by decide, ?_⟩
  · simp [rowCircuit, Monotone2]
  · decide +kernel
def columnCircuit : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [18, 14]⟩, ⟨.or, [3, 19]⟩], 17⟩
theorem columnBound : Monotone2 columnCircuit ∧ columnCircuit.size = 13 ∧
    ∀ u v : Fin 4, 0 < v.val →
       columnCircuit.eval (PEqualNP.Represents.oneEach u v) = (857 : ℕ).testBit (4*u.val+v.val) ∧
       ({columnCircuit with output := 20} : Circuit).eval (PEqualNP.Represents.oneEach u v) = !((857 : ℕ).testBit (4*u.val+v.val)) := by
  refine ⟨?_, by decide, ?_⟩
  · simp [columnCircuit, Monotone2]
  · decide +kernel
end Projection857
