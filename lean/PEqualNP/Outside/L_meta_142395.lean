import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142395 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966858357981184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 3]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
