import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165954 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678129739989385215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
