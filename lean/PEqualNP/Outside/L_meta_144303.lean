import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144303 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263507410083293 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
