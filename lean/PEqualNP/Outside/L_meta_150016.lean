import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150016 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506380106059941382 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 7]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
