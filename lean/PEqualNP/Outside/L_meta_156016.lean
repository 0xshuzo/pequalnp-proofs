import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156016 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22611821702698325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
