import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142272 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060807937792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
