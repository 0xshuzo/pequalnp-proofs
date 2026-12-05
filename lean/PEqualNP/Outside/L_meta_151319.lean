import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151319 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149953675624505344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
