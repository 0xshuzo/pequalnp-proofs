import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171364 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085103142326964111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
