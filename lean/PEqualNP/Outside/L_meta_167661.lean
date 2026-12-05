import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167661 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (89408334222677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
