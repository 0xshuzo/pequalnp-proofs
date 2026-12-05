import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152458 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966858609839875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
