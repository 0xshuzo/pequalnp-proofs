import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157556 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723666646005906170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
