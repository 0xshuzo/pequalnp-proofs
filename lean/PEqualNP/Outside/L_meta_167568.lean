import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167568 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3453342685349068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
