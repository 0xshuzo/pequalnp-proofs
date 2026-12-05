import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154305 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (768438411691294880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
