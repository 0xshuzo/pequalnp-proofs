import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168204 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4878898164662272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 5]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
