import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146612 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868068828428308239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
