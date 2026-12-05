import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166206 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336462602469320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 3]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
