import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152850 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650271623785130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [0, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
