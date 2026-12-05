import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152970 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518897147392768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
