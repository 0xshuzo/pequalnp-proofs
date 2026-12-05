import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149680 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838282270690548121 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
