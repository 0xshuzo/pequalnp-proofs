import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157182 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266389569940138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [12, 0]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
