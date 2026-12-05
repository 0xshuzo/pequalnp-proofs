import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157496 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (562992903225354 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [0]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
