import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146411 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084988019184158856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
