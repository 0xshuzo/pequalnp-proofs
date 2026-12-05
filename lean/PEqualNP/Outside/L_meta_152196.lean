import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152196 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085091558547477845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
