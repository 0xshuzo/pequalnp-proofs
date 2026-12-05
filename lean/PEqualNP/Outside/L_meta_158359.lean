import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158359 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655769166196495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [2]⟩, ⟨.or, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
