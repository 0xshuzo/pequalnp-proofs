import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158057 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1099511562495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
