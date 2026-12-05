import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154306 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070694699007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
