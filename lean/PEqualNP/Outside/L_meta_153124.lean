import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153124 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723407250108624815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 6]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
