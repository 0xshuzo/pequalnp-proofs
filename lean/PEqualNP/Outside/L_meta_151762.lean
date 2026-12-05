import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151762 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446567053937565440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
