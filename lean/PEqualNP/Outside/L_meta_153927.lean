import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153927 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085103554643824623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [2]⟩, ⟨.or, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
