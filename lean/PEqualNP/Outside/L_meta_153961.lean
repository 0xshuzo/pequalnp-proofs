import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153961 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740556131335168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
