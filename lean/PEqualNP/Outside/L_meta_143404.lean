import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143404 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477096141040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [2, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
