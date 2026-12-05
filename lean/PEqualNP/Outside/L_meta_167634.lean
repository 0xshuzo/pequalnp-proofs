import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167634 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153703196428730538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
