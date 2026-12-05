import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156006 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762180415177215199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
