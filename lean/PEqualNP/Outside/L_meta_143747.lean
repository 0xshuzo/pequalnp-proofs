import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143747 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3602934677477785600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 3]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
