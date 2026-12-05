import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159174 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071755762571 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
