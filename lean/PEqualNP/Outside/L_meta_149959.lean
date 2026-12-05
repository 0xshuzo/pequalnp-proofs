import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149959 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432319310078410752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
