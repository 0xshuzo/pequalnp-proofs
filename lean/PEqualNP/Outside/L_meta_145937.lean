import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145937 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374897585904156672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 5]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
