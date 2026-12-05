import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165914 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442451584608681984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
