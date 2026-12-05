import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150538 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295012390721849344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
