import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166094 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658017014808570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 7]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
