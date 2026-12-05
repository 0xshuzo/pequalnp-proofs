import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154304 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446705955874799616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
