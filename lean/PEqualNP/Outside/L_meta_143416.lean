import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143416 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8070573681576833024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
