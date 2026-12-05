import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159359 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925718049445205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
