import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152883 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689311285317664768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
