import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156592 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229781834439201008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [8, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
