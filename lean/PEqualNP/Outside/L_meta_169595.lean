import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169595 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940089119791120384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
