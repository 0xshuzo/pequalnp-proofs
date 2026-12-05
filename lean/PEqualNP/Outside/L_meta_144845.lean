import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144845 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480333082864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
