import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166005 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102338352152371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
