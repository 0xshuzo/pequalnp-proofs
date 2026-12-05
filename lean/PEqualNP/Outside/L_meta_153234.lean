import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153234 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1022202277614 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
