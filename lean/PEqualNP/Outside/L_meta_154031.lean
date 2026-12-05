import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154031 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573994436947694 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
