import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165948 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (274442290138648335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
