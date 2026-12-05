import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147737 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229710309516180732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
