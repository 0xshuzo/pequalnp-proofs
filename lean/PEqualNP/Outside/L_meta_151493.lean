import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151493 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217073501230792704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
