import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146743 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4971693610014540031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [3]⟩, ⟨.or, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
