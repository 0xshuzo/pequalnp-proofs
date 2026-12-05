import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167418 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (35322350018592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
