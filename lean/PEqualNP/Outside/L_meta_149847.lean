import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149847 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (227663331512079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
