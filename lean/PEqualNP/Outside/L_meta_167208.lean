import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167208 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321578169344659215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
