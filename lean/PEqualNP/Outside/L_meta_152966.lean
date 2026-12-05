import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152966 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519481279656891 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 4]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
