import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169890 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443929280992116735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
