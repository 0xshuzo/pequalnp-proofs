import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165972 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085040967377809648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [9, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
