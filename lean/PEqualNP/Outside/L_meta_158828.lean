import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158828 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687777559971840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
