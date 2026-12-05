import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143325 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197745777052134058 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 0]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
