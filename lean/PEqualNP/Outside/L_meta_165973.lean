import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165973 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740556080807116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
