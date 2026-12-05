import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146660 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389135239268226321 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
