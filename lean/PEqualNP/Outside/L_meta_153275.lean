import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153275 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446539358388307407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
