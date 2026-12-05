import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144921 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196671612285091840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
