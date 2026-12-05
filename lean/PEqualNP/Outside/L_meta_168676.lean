import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168676 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073355848362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
