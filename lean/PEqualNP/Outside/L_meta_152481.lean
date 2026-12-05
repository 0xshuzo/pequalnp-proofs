import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152481 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348800998014976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
