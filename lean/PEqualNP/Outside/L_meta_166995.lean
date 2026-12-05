import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166995 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361657969770561520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
