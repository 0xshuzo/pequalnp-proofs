import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154850 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446722962334720000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
