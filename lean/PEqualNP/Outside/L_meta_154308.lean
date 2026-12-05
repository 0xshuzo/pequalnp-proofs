import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154308 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14843808295881264383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
