import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157183 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152939100987259392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
