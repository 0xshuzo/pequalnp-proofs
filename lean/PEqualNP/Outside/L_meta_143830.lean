import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143830 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446722087771958272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
