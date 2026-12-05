import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157250 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443928593798004735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
