import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165000 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3377751260135436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
