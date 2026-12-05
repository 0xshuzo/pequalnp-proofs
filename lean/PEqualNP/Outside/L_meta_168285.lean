import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168285 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388629994979520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
