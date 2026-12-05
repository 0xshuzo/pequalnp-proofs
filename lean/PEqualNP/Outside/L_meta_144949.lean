import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144949 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56075093081856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
