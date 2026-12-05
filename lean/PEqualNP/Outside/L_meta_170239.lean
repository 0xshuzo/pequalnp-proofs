import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170239 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085325788302539771 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 8]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
