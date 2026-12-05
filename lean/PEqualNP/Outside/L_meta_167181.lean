import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167181 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661999653421055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
