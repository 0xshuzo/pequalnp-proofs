import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143160 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557351571215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
