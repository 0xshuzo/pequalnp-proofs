import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142596 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151729486816608255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
