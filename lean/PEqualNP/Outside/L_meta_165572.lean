import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165572 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446660180113358848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 5]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
