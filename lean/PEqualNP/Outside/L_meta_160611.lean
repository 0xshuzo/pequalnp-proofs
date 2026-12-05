import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160611 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481391046650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [2, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
