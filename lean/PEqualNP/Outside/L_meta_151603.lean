import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151603 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (277953103527936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
