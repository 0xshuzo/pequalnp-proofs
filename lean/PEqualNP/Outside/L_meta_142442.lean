import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142442 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3399988125545508783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
