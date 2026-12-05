import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154303 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15132044169658225151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 7]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
