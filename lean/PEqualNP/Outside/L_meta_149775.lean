import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149775 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740775174664447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
