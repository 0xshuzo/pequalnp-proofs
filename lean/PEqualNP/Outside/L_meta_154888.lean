import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154888 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084987160195942400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
