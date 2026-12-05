import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169432 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069425725600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
