import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144852 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845751813346492160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
