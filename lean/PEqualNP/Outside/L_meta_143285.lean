import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143285 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14636694493986816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
