import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153313 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3528570312221786112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
