import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145890 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919131460931437568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 1]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
