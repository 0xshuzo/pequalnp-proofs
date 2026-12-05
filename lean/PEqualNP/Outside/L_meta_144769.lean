import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144769 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919131752921841728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [6, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
