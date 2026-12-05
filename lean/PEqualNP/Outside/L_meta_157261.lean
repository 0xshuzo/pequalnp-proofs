import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157261 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14065800688293888819 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
