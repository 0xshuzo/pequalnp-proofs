import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157925 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (206158430448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
