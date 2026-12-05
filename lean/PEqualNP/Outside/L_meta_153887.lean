import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153887 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2319389199166349360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
