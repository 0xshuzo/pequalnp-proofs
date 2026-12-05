import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169684 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214546247680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
