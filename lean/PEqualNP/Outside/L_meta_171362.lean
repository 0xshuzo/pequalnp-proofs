import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171362 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196765437288470015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
