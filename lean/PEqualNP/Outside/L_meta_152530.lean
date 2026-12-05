import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152530 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376374638126391135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
