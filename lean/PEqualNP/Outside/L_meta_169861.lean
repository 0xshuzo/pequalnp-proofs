import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169861 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13816938794068189344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
