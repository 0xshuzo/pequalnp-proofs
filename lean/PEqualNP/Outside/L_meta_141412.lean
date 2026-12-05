import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141412 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739679958006784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 4]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
