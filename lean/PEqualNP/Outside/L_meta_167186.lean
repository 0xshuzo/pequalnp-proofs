import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167186 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336673307856640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
