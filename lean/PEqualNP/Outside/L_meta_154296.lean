import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154296 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (519892214910224183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
