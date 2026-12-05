import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153698 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4283826175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
