import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157839 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15055798471387836656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
