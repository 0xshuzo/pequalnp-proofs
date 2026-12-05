import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168115 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598833438720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [4, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
