import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170577 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1060856922359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [6, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
