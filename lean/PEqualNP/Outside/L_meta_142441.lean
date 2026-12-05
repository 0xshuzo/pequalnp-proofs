import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142441 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746713414995542016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
