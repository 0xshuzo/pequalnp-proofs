import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170183 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446604027710898336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
