import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149018 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629788722542432336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
