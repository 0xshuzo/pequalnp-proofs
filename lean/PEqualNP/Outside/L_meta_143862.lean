import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143862 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462600737128448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 4]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
