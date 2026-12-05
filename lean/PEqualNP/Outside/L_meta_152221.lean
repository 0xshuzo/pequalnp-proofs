import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152221 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3690699891194462207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
