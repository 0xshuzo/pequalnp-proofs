import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153496 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659513690911932415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [12, 9]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
