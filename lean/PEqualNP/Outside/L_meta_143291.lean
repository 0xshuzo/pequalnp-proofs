import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143291 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670572209261772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 1]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
