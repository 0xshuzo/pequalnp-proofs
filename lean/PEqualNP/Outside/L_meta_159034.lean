import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159034 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214294637567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
