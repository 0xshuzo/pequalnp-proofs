import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143007 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373840942294433020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 2]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
