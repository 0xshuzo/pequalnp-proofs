import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151912 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56294136392362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
