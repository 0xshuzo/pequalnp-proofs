import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164468 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598783369987 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
