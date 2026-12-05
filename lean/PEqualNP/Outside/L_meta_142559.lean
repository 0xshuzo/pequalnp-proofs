import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142559 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8589339977252566835 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [6, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
