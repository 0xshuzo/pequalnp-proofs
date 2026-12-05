import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144380 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302063728067084287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
