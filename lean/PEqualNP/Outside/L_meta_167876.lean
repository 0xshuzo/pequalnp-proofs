import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167876 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170374479970304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 1]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
