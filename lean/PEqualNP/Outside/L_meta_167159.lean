import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167159 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196936527310745840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
