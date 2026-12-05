import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157474 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910784321944576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
