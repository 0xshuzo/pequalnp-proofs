import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158629 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389146569391955807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
