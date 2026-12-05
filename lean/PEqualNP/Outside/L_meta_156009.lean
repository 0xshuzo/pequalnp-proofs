import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156009 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462585842368256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
