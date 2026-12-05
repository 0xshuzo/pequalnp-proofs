import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143995 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892597345383765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
