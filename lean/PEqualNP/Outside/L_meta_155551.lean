import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155551 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427519885987492659 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
