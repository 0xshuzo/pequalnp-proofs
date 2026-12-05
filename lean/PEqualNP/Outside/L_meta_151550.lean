import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151550 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308997435374 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
