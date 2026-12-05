import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143824 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348817925239024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
