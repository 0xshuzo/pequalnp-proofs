import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159172 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7397838221103245994 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
