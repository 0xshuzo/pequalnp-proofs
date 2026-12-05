import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143905 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723551759347760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 6]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
