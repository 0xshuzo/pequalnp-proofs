import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158146 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085103624171765759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
