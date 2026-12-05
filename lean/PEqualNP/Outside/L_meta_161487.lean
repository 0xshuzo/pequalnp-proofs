import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161487 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229820468816869239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
