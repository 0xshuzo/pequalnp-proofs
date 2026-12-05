import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146233 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574521474957989205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
