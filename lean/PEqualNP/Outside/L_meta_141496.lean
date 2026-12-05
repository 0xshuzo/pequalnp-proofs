import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141496 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069583014410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 5]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
