import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146272 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455272147882277626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
