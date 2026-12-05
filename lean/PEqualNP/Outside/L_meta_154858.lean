import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154858 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799841585251221504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [12, 8]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
