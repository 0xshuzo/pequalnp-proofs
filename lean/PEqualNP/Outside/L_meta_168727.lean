import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168727 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681792512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
