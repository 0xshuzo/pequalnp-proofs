import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142419 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072242112648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 5]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
