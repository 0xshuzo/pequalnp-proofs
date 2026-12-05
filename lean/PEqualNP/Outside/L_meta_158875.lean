import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158875 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463625229959372 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
