import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159299 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12105675801190508544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
