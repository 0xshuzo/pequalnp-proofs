import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150915 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546752910925212591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [12, 0]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
