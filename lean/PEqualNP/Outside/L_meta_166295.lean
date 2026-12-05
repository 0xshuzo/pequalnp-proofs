import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166295 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263505978425344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
