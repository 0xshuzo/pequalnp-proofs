import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154370 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52636039700480051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
