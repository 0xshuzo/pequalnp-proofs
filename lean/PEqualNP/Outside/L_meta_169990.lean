import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169990 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125175869829860352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 8]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
