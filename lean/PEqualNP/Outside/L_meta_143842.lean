import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143842 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829744681943040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
