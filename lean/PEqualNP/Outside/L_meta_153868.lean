import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153868 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046526355044827136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [12, 9]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
