import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142247 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477367664688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
