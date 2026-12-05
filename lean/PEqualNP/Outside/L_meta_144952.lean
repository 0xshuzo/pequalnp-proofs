import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144952 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (251723520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
