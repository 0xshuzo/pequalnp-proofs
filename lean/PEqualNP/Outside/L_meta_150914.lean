import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150914 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958778630482568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
