import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140481 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967623816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 1]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
