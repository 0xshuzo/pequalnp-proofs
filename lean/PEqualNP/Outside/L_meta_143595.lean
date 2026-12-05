import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143595 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586064156738367146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
