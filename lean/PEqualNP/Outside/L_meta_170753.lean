import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170753 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374950365683564544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
