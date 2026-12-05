import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167896 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (21956070390759662 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
