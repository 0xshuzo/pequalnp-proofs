import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167990 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17587891080123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
