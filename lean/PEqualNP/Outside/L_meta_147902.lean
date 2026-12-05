import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147902 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567555522800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
