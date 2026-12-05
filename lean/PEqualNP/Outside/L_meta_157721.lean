import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157721 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479160126701439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
