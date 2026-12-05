import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167273 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12304021923586637824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [12, 5]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
