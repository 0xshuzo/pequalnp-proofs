import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149779 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135226449646 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
