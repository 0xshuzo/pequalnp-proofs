import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143835 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5832250510525092080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 2]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
