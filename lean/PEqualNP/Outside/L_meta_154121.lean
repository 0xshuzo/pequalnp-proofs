import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154121 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17366431043984422149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
