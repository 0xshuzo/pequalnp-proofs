import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151798 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (186959926438410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
