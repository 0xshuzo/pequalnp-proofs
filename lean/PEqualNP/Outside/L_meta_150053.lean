import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150053 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3137387264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
