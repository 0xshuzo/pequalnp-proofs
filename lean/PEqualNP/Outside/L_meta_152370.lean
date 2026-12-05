import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152370 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735234666854389 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
