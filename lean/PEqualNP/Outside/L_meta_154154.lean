import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154154 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370262275132489727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
