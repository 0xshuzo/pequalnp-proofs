import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156759 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588703774949616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
