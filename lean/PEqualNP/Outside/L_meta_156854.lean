import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156854 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556425729343488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
