import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141434 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889117811143347983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
