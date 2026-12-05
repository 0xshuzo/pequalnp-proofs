import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169120 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686480476942336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
