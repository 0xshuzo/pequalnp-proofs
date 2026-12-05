import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143226 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073696182271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
