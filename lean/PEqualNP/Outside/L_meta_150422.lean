import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150422 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462615912644659 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
