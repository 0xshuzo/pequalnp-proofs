import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171302 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658034195048960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
