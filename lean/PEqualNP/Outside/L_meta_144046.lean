import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144046 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080863910820577280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 7]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
