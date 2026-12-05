import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151789 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395255700097546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
