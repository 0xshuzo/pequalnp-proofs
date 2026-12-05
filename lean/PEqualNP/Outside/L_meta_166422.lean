import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166422 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1130122031756410880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
