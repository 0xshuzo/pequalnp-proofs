import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146308 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723399520851790860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
