import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151472 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102593379602191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
