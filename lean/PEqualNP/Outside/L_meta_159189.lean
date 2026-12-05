import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159189 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321717737175843071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
