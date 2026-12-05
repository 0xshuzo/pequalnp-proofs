import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142436 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462594436759534 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 3]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
