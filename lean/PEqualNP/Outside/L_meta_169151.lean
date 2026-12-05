import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169151 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395255548511493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
