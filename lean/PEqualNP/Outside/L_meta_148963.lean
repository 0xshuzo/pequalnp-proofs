import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148963 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432070682036797610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
