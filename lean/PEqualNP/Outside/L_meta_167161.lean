import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167161 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574436484006054024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
