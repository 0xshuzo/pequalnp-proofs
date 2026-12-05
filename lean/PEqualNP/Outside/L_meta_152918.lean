import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152918 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1407439324774655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
