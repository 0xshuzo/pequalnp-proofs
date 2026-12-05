import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142654 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967074180051763 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
