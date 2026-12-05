import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156260 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444773718791094016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
