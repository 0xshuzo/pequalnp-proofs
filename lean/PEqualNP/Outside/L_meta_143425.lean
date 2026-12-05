import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143425 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777217717193983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
