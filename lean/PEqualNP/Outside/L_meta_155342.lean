import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155342 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070857381205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
