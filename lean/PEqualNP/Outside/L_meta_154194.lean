import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154194 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (258295038208746 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
