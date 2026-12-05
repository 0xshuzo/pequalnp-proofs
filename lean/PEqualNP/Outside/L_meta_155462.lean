import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155462 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1277634414157365418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
