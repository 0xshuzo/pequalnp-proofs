import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142400 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820870539225770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
